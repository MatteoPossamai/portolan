import Portolan.UC.Impl

/-! Ready-made machines, to build protocols and ideal worlds.
    Two parties, one message: party 0 sends, party 1 receives.

    The ideal channels come from Canetti, "Universally Composable Security", version of 2018:
    https://eccc.weizmann.ac.il/report/2001/016/revision/6/download
-/

set_option autoImplicit false

namespace Protocols

  open UC.Impl

  /-- What travels in a message. M: plain messages, C: ciphertexts, K: keys -/
  inductive Packet (M C K : Type) where
    | empty
    | plain (m : M)             -- a readable message
    | cipher (c : C)            -- an encrypted message
    | size (n : Nat)            -- only the length of a message
    | getKey                    -- "give me the shared key"
    | key (k : K)
    | deliver (ok : Bool)       -- attacker's order: true = the message, false = an error
    | reject                    -- "something went wrong"
    deriving Repr, DecidableEq

  instance {M C K : Type} : Inhabited (Packet M C K) := ⟨.empty⟩

  /-- A normal message -/
  def send {α : Type} {n : Nat} (src dst : Endpoint n) (p : α) : Option (Message α n) :=
    some { src := src, dst := dst, kind := .normal, payload := p }

  /-! ## Ideal world -/

  /-- Dummy party: passes valid inputs from Z to F, and everything from F to Z. Never thinks -/
  def dummy {α : Type} {n : Nat} (i : Fin n) (valid : α → Bool) : Machine α n where
    State := Unit
    state := ()
    step s msg := pure (s,
      match msg.src with
      | .env => if valid msg.payload then send (.party i) .func msg.payload else none
      | .func => send (.party i) .env msg.payload
      | _ => none)

  /-- Ideal world for one message: dummy parties around F. Only the sender has an input -/
  def ideal {M C K : Type} (F : Machine (Packet M C K) 2) : Prot (Packet M C K) 2 where
    parties := fun i => dummy i (fun p =>
      match i, p with
      | 0, .plain _ => true
      | _, _ => false)
    func := F

  /-- What the ideal channel remembers -/
  structure ChannelState (M : Type) where
    msg : Option M              -- what party 0 sent
    closed : Bool               -- party 1 already got its answer

  /-- Ideal channel for one message:

       party 0 --plain m--> F --leak m--> attacker
       party 1 <--plain m-- F <--deliver-- attacker

     `leak m` is all that the attacker learns. It can delay, drop or break the message, but never
     change it. A second message, or a delivery that is not possible, gives `reject`.

     Source: Canetti (2018), §6.2.2, Figure 12, with `leak` as the leakage function. Differences:
     - the attacker can cause an error that party 1 sees. There, a wrong order does nothing
     - a second message gives an error to the sender. There, it does nothing
     - the sender and the receiver are fixed, and nobody can be corrupted
  -/
  def channel {M C K : Type} (leak : M → Packet M C K) : Machine (Packet M C K) 2 where
    State := ChannelState M
    state := { msg := none, closed := false }
    step s msg := pure (
      match msg.src, msg.payload with
      | .party 0, .plain m =>
        match s.msg with
        | none => ({ s with msg := some m }, send .func .adv (leak m))
        | some _ => (s, send .func (.party 0) .reject)
      | .adv, .deliver ok =>
        match s.closed, ok, s.msg with
        | false, true, some m => ({ s with closed := true }, send .func (.party 1) (.plain m))
        | _, _, _ => ({ s with closed := true }, send .func (.party 1) .reject)
      | _, _ => (s, none))

  /-- Authenticated channel: the attacker reads the message, but cannot change it.
  Source: F_auth in Canetti (2018), §6.2.1, Figure 11. Differences: see `channel` -/
  def F_AUTH {M C K : Type} : Machine (Packet M C K) 2 := channel (fun m => .plain m)

  /-- Secure channel: the attacker learns only the length.
  Source: F_smt in Canetti (2018), §6.2.2, Figure 12. Differences: see `channel` -/
  def F_SC {M C K : Type} (len : M → Nat) : Machine (Packet M C K) 2 :=
    channel (fun m => .size (len m))

  /-! ## Real world -/

  /-- Raw network: the attacker reads everything, and chooses what party 1 receives.
  Our own machine, not taken from a paper -/
  def F_RAW {M C K : Type} : Machine (Packet M C K) 2 where
    State := Unit
    state := ()
    step s msg := pure (s,
      match msg.src, msg.payload with
      | .party _, .cipher c => send .func .adv (.cipher c)
      | .adv, .cipher c => send .func (.party 1) (.cipher c)
      | _, _ => none)

  /-- The key we already have, or a new one -/
  def fetch {K : Type} (keyGen : Prob.Rand K) : Option K → Prob.Rand K
    | some k => pure k
    | none => keyGen

  /-- Shared key: made at the first request, then always the same. The attacker gets no answer.
  Our own machine, not taken from a paper: it assumes that the key is already shared -/
  def F_KEY {M C K : Type} (keyGen : Prob.Rand K) : Machine (Packet M C K) 2 where
    State := Option K
    state := none
    step s msg :=
      match msg.src, msg.payload with
      | .party i, .getKey => do
        let k ← fetch keyGen s
        pure (some k, send .func (.party i) (.key k))
      | _, _ => pure (s, none)

  /-- Two services in one: key requests go to F, the rest to G -/
  def withKey {M C K : Type} (F G : Machine (Packet M C K) 2) : Machine (Packet M C K) 2 where
    State := F.State × G.State
    state := (F.state, G.state)
    step s msg :=
      match msg.payload with
      | .getKey => do
        let (f, out) ← F.step s.1 msg
        pure ((f, s.2), out)
      | _ => do
        let (g, out) ← G.step s.2 msg
        pure ((s.1, g), out)

end Protocols
