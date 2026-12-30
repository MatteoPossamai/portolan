import Portolan.Protocols.Gadgets

/-! A full security proof, from the first machine to the theorem, all inside perfect UC.

    One-time pad (OTP): to hide one bit m, send `c = m xor k`, where the key k is a secret coin.

      real world    Z ─m─► sender ─c─► F_AUTH ─c─► receiver ─m─► Z      the attacker sees c
      ideal world   Z ─m─► dummy  ─m─► F_SC   ─m─► dummy    ─m─► Z      it sees only "1 bit"

    Result (`otp_realizes_sc`): nobody can tell these two worlds apart, with no error at all.

    To prove your own protocol, follow the same parts:
      1. Protocol     what the parties do
      2. Simulator    how to fake what the attacker sees
      3. Try it       run both worlds, before proving anything
      4. One step     what a single message does
      5. The coin     why the fake is perfect: the only cryptography in the proof
      6. Same run     both worlds, compared move by move
      7. Result

    First time here? Read 1, 2, 3, 5 and 7. Parts 4 and 6 only follow messages around.
-/

set_option autoImplicit false

namespace Example2

  open UC.Impl Protocols Prob

  /-- Messages, ciphertexts and keys are all one bit -/
  abbrev P := Packet Bool Bool Bool

  /-! ## 1. Protocol -/

  /-- Remembers the message to send, and if the key was already used -/
  def sender : Machine P 2 where
    State := Option Bool × Bool
    state := (none, false)
    step s msg := pure (
      match msg.src, msg.payload with
      | .env, .plain m => ((some m, s.2), send (.party 0) .func .getKey)
      | .func, .key k =>
        match s with
        | (some m, false) => ((none, true), send (.party 0) .func (.plain (xor m k)))
        | _ => ((none, s.2), send (.party 0) .env .reject)     -- a pad is used only once
      | _, _ => (s, none))

  /-- Remembers the ciphertext to open. After an error it does not ask for the key: so the key is
  made exactly when the message is sent, never before -/
  def receiver : Machine P 2 where
    State := Option Bool
    state := none
    step s msg := pure (
      match msg.src, msg.payload with
      | .func, .plain c => (some c, send (.party 1) .func .getKey)
      | .func, .key k =>
        match s with
        | some c => (none, send (.party 1) .env (.plain (xor c k)))
        | none => (none, send (.party 1) .env .reject)
      | .func, .reject => (none, send (.party 1) .env .reject)
      | _, _ => (s, none))

  /-- The real protocol: the key is one coin, and the network is authenticated -/
  def π_OTP : Prot P 2 where
    parties := fun i => match i with
      | 0 => sender
      | 1 => receiver
    func := withKey (F_KEY coin) F_AUTH

  /-- The length of a message: always 1 bit -/
  def len (_ : Bool) : Nat := 1

  /-! ## 2. Simulator

      F_SC ──"1 bit was sent"──► simulator ──a fresh coin, as c──► A (runs inside)
      F_SC ◄──────orders──────── simulator ◄───────orders───────── A
  -/

  /-- Plays the network for A. It never knows m, so it shows a fresh coin instead of `m xor k`.
  Everything else passes through unchanged -/
  def simulator (A : Machine P 2) : Machine P 2 where
    State := A.State
    state := A.state
    step a msg :=
      match msg.src, msg.payload with
      | .func, .size _ => do
        let c ← coin
        A.step a { msg with payload := .plain c }
      | _, _ => A.step a msg

  /-! ## 3. Try it

    A run is a test, not a proof. But if the numbers differ, there is nothing to prove. -/

  /-- Shows Z everything it sees, and orders the delivery when Z writes to it -/
  def curious : Machine P 2 where
    State := Unit
    state := ()
    step s msg := pure (s,
      if msg.src = .env then send .adv .func (.deliver true) else send .adv .env msg.payload)

  /-- Sends m, orders the delivery, then answers 1 if it saw the ciphertext c and the output m' -/
  def tester (m c m' : Bool) : Machine P 2 where
    State := Nat × Bool
    state := (0, true)
    step s msg := pure (
      match s.1 with
      | 0 => ((1, true), send .env (.party 0) (.plain m))
      | 1 => ((2, msg.payload = .plain c), send .env .adv .empty)
      | _ => (s, some ⟨.env, .env, .final (s.2 && msg.payload = .plain m'), .empty⟩))

  /-- (real, ideal): the probability that `tester` answers 1 -/
  def compare (m c m' : Bool) : Rat × Rat :=
    let answer (p : Prot P 2) (A : Machine P 2) : Rat :=
      Pr (exec 20 p A (tester m c m')) (fun b => b = some true)
    (answer π_OTP curious, answer (ideal (F_SC len)) (simulator curious))

  #eval compare true true true        -- c = 1, output 1
  #eval compare true false true       -- c = 0, output 1
  #eval compare true true false       -- the output is never wrong

  /- Output:

  (1 / 2, 1 / 2)
  (1 / 2, 1 / 2)      ← c is a fair coin: it says nothing about m
  (0, 0)

  -/

  /-! ## 4. One step -/

  /-- The probability that Z answers b, in a run of at most K messages that starts with msg -/
  abbrev pr (b : Bool) (K : Nat) (w : World P 2) (msg : Message P 2) : Rat :=
    Pr (run K w msg) (fun r => r.1 = some b)

  /-- One message to a machine that is not Z: the machine runs, then the rest of the run.
  True also for K = 0, because then both sides are 0 -/
  theorem hop (b : Bool) (K : Nat) (w : World P 2) (msg : Message P 2) (e : Endpoint 2)
      (hr : resolve w msg.dst = e) (he : e ≠ .env) :
      pr b K w msg = Pr ((getMachine w e).step (getMachine w e).state msg >>= fun r =>
        run (K - 1) (setMachine w e { getMachine w e with state := r.1 }) (outgoing e r.2))
        (fun r => r.1 = some b) := by
    cases K with
    | zero => exact (Pr_const _ (pure (none, [])) _).symm
    | succ k =>
      simp only [pr, run, Nat.add_sub_cancel]
      rw [hr]
      refine Pr_bind_congr _ _ _ _ _ fun r => ?_
      cases e with
      | env => exact absurd rfl he
      | _ => exact Pr_map _ (fun q : Option Bool × List (Message P 2) => (q.1, [] ++ q.2)) _

  /-- One message to Z. If the rest of the run is at most as likely in w as in w', whatever Z
  does, then so is the whole run -/
  theorem env_le {b : Bool} {k k' : Nat} {w w' : World P 2} (E : Machine P 2) (msg : Message P 2)
      (hd : msg.dst = .env)
      (h : ∀ (z : E.State) (m : Message P 2), m.src = .env → m.dst ≠ .func →
        pr b k { w with env := { E with state := z } } m ≤
          pr b k' { w' with env := { E with state := z } } m) :
      pr b (k + 1) { w with env := E } msg ≤ pr b (k' + 1) { w' with env := E } msg := by
    simp only [pr]
    rw [run_env k w E msg (by rw [hd]; rfl), run_env k' w' E msg (by rw [hd]; rfl)]
    refine Pr_bind_le _ _ _ _ _ fun r => ?_
    unfold afterEnv
    split
    · exact Rat.le_refl
    · rw [Pr_map, Pr_map]
      refine h r.1 _ ?_ ?_ <;> unfold outgoing <;> split
      · rfl
      · rfl
      · simp
      · rename_i x hx
        have := (Option.filter_eq_some_iff.mp hx).2
        intro hf; simp only at hf; simp [hf, allowed] at this

  /-- More messages never make an answer less likely -/
  theorem more_messages {b : Bool} {k k' : Nat} (h : k ≤ k') (w : World P 2)
      (msg : Message P 2) : pr b k w msg ≤ pr b k' w msg := by
    induction h with
    | refl => exact Rat.le_refl
    | step _ ih => exact Rat.le_trans ih (run_mono _ w msg _ fun _ => rfl)

  /-! ## 5. The coin -/

  /-- `m xor k` is a fair coin when k is: the ciphertext can be replaced by a fresh coin -/
  theorem xor_coin {γ : Type} (m : Bool) (f : Bool → Rand γ) (E : γ → Bool) :
      Pr (coin >>= fun k => f (xor m k)) E = Pr (coin >>= f) E := by
    cases m
    · simp
    · show (Pr (f true) E + Pr (f false) E) / 2 = (Pr (f false) E + Pr (f true) E) / 2
      rw [Rat.add_comm]

  /-! ## 6. Same run

    `Moment` is a photo of the run between two moves of Z and A. Both worlds can be rebuilt from
    the same photo, so they always match:

                         real world                       ideal world
      nothing sent       no key, F_AUTH empty             F_SC empty
      m sent, A saw c    key = m xor c, F_AUTH has c      F_SC has m
  -/

  /-- What both worlds have in common -/
  structure Moment (A E : Machine P 2) where
    a : A.State
    z : E.State
    sent : Option (Bool × Bool)         -- (m, c), after the message was sent
    closed : Bool                       -- a delivery was already tried
    msg : Message P 2                   -- the message on its way

  /-- The real world, with the memory of each machine -/
  def realWith (A E : Machine P 2) (a : A.State) (z : E.State) (s : sender.State)
      (r : receiver.State) (key : Option Bool) (auth : ChannelState Bool) : World P 2 where
    parties := fun i => match i with
      | 0 => { sender with state := s }
      | 1 => { receiver with state := r }
    func := { withKey (F_KEY coin) F_AUTH with state := (key, auth) }
    adv := { A with state := a }
    env := { E with state := z }
    corruptedSet := corruptedSet

  /-- The ideal world, with the memory of each machine -/
  def idealWith (A E : Machine P 2) (a : A.State) (z : E.State) (sc : ChannelState Bool) :
      World P 2 where
    parties := (ideal (F_SC len)).parties
    func := { F_SC len with state := sc }
    adv := { simulator A with state := a }
    env := { E with state := z }
    corruptedSet := corruptedSet

  variable {A E : Machine P 2} {b : Bool} {K : Nat} {a : A.State} {z : E.State}
    {s s' : sender.State} {r r' : receiver.State} {key key' : Option Bool}
    {auth auth' sc sc' : ChannelState Bool} {src : Endpoint 2} {kind : MsgKind} {p : P}
    {out : Option (Message P 2)}

  /-- The real world of a photo -/
  def Moment.real (t : Moment A E) : World P 2 :=
    realWith A E t.a t.z (none, t.sent.isSome) none (t.sent.map fun (m, c) => xor m c)
      ⟨t.sent.map (·.2), t.closed⟩

  /-- The ideal world of a photo -/
  def Moment.ideal (t : Moment A E) : World P 2 :=
    idealWith A E t.a t.z ⟨t.sent.map (·.1), t.closed⟩

  /-- Photos are taken only when a message goes to Z, or was just written by A or Z -/
  def Moment.ok (t : Moment A E) : Prop :=
    t.msg.dst = .env ∨ t.msg.src = .adv ∨ (t.msg.src = .env ∧ t.msg.dst ≠ .func)

  /-- How many messages the real world can still lose: it asks for the key once to send, and once
  to receive. Each time costs 2 messages, and nobody asks in the ideal world -/
  def Moment.spare (t : Moment A E) : Nat :=
    (if t.sent.isSome then 0 else 2) + (if t.closed then 0 else 2)

  /-- From photo t, both worlds reach the same next photo, chosen by the same coins x.
  It takes n messages in the real world, and n' in the ideal one -/
  def SameMove (t : Moment A E) : Prop :=
    ∃ (β : Type) (x : Rand β) (next : β → Moment A E) (n n' : Nat),
      1 ≤ n' ∧ n' ≤ n ∧
      (∀ r, (next r).ok ∧ n + (next r).spare ≤ n' + t.spare) ∧
      (∀ b K, pr b K t.real t.msg =
        Pr (x >>= fun r => run (K - n) (next r).real (next r).msg) (fun r => r.1 = some b)) ∧
      (∀ b K, pr b K t.ideal t.msg =
        Pr (x >>= fun r => run (K - n') (next r).ideal (next r).msg) (fun r => r.1 = some b))

  /-- `SameMove` without coins -/
  theorem same_move {t : Moment A E} (t' : Moment A E) (n n' : Nat) (h1 : 1 ≤ n') (h2 : n' ≤ n)
      (hok : t'.ok) (hn : n + t'.spare ≤ n' + t.spare)
      (hr : ∀ b K, pr b K t.real t.msg = pr b (K - n) t'.real t'.msg)
      (hi : ∀ b K, pr b K t.ideal t.msg = pr b (K - n') t'.ideal t'.msg) : SameMove t :=
    ⟨Unit, pure (), fun _ => t', n, n', h1, h2, fun _ => ⟨hok, hn⟩, hr, hi⟩

  /-! `hop` for each machine that flips no coins. `h` says what the machine does, and `rfl` is
    enough to prove it -/

  /-- `hop` for a party. `ps`: the parties after it -/
  theorem hop_party {w : World P 2} {i : Fin 2} {s' : (w.parties i).State}
      (ps : Fin 2 → Machine P 2) (hc : w.corruptedSet = corruptedSet)
      (h : (w.parties i).step (w.parties i).state ⟨src, .party i, kind, p⟩ = pure (s', out))
      (hp : ∀ j, (if j = i then { w.parties i with state := s' } else w.parties j) = ps j) :
      pr b K w ⟨src, .party i, kind, p⟩ =
        pr b (K - 1) { w with parties := ps } (outgoing (.party i) out) := by
    rw [hop b K _ _ (.party i) (by simp [resolve, hc, corruptedSet]) (by simp)]
    refine (congrArg (fun x => Pr (x >>= _) _) h).trans ?_
    simp only [pure_bind, setMachine, getMachine, funext hp]

  theorem hop_sender (h : sender.step s ⟨src, .party 0, kind, p⟩ = pure (s', out)) :
      pr b K (realWith A E a z s r key auth) ⟨src, .party 0, kind, p⟩ =
        pr b (K - 1) (realWith A E a z s' r key auth) (outgoing (.party 0) out) :=
    hop_party _ rfl h fun j => match j with | 0 => rfl | 1 => rfl

  theorem hop_receiver (h : receiver.step r ⟨src, .party 1, kind, p⟩ = pure (r', out)) :
      pr b K (realWith A E a z s r key auth) ⟨src, .party 1, kind, p⟩ =
        pr b (K - 1) (realWith A E a z s r' key auth) (outgoing (.party 1) out) :=
    hop_party _ rfl h fun j => match j with | 0 => rfl | 1 => rfl

  theorem hop_dummy (i : Fin 2)
      (h : ((ideal (F_SC len)).parties i).step () ⟨src, .party i, kind, p⟩ = pure ((), out)) :
      pr b K (idealWith A E a z sc) ⟨src, .party i, kind, p⟩ =
        pr b (K - 1) (idealWith A E a z sc) (outgoing (.party i) out) :=
    hop_party _ rfl h fun j => by split <;> [subst j; skip] <;> rfl

  theorem hop_network (h : (withKey (F_KEY coin) F_AUTH).step (key, auth) ⟨src, .func, kind, p⟩ =
      pure ((key', auth'), out)) :
      pr b K (realWith A E a z s r key auth) ⟨src, .func, kind, p⟩ =
        pr b (K - 1) (realWith A E a z s r key' auth') (outgoing .func out) :=
    (hop b K _ _ .func rfl (by simp)).trans (congrArg (fun x => Pr (x >>= _) _) h)

  theorem hop_sc (h : (F_SC len).step sc ⟨src, .func, kind, p⟩ = pure (sc', out)) :
      pr b K (idealWith A E a z sc) ⟨src, .func, kind, p⟩ =
        pr b (K - 1) (idealWith A E a z sc') (outgoing .func out) :=
    (hop b K _ _ .func rfl (by simp)).trans (congrArg (fun x => Pr (x >>= _) _) h)

  /-! Now every kind of message, one at a time -/

  theorem ok_adv (a : A.State) (z : E.State) (sent : Option (Bool × Bool)) (closed : Bool)
      (out : Option (Message P 2)) : (⟨a, z, sent, closed, outgoing .adv out⟩ : Moment A E).ok := by
    cases h : out.filter (fun m => allowed .adv m.dst) <;> simp [Moment.ok, outgoing, h]

  /-- A message to A: it makes the same move in both worlds -/
  theorem move_adv (t : Moment A E) (hok : t.ok) (hd : t.msg.dst = .adv) : SameMove t := by
    obtain ⟨a, z, sent, closed, ⟨src, dst, kind, p⟩⟩ := t
    subst hd
    refine ⟨_, A.step a ⟨src, .adv, kind, p⟩,
      fun r => ⟨r.1, z, sent, closed, outgoing .adv r.2⟩, 1, 1, le_refl _, le_refl _,
      fun r => ⟨ok_adv .., le_refl _⟩, fun b K => hop b K _ _ .adv rfl (by simp), fun b K => ?_⟩
    refine (hop b K _ _ .adv rfl (by simp)).trans ?_
    cases src with
    | func => simp [Moment.ok] at hok
    | _ => rfl

  /-- Z gives the first message to the sender. Both worlds go on until A saw c and moved -/
  theorem move_send (a : A.State) (z : E.State) (closed : Bool) (kind : MsgKind) (m : Bool) :
      SameMove (⟨a, z, none, closed, ⟨.env, .party 0, kind, .plain m⟩⟩ : Moment A E) := by
    let see (c : Bool) := A.step a ⟨.func, .adv, .normal, .plain c⟩
    refine ⟨_, coin >>= fun c => see c >>= fun r => pure (c, r),
      fun r => ⟨r.2.1, z, some (m, r.1), closed, outgoing .adv r.2.2⟩, 5, 3,
      by omega, by omega, fun r => ⟨ok_adv .., by simp [Moment.spare]; omega⟩,
      fun b K => ?_, fun b K => ?_⟩ <;> simp only [bind_assoc, pure_bind]
    · -- the sender asks for the key, and F_KEY flips the coin k
      refine (hop_sender rfl).trans ((hop b _ _ _ .func rfl (by simp)).trans ?_)
      -- A sees c = m xor k: a fair coin
      rw [← xor_coin m]
      refine Pr_bind_congr coin _ _ _ _ fun k => ?_
      refine (hop_sender rfl).trans ((hop_network rfl).trans
        ((hop b _ _ _ .adv rfl (by simp)).trans ?_))
      have hk : xor m (xor m k) = k := by cases m <;> cases k <;> rfl
      simp only [Moment.real, Option.map, hk]
      rfl
    · -- F_SC says "1 bit", and the simulator flips the coin c
      refine (hop_dummy 0 rfl).trans ((hop_sc rfl).trans
        ((hop b _ _ _ .adv rfl (by simp)).trans ?_))
      exact Pr_bind_congr coin _ _ _ _ fun c => rfl

  /-- A message to a party, from Z or A -/
  theorem move_party (t : Moment A E) (hok : t.ok) (i : Fin 2) (hd : t.msg.dst = .party i) :
      SameMove t := by
    obtain ⟨a, z, sent, closed, ⟨src, dst, kind, p⟩⟩ := t
    subst hd
    -- the party ignores the message, and Z goes on
    have ignored (hr : ∀ b K, _) (hi : ∀ b K, _) :=
      same_move (t := ⟨a, z, sent, closed, ⟨src, .party i, kind, p⟩⟩)
        ⟨a, z, sent, closed, outgoing (.party i) none⟩ 1 1 (le_refl _) (le_refl _) (.inl rfl)
        (le_refl _) hr hi
    match src with
    | .party _ | .func => simp [Moment.ok] at hok
    | .adv =>
      match i with
      | 0 => exact ignored (fun b K => hop_sender rfl) (fun b K => hop_dummy 0 rfl)
      | 1 => exact ignored (fun b K => hop_receiver rfl) (fun b K => hop_dummy 1 rfl)
    | .env =>
      match i with
      | 1 => exact ignored (fun b K => hop_receiver rfl) (fun b K => hop_dummy 1 rfl)
      | 0 =>
        cases p with
        | plain m =>
          cases sent with
          | none => exact move_send a z closed kind m
          | some mc =>                          -- the key is used only once
            exact same_move ⟨a, z, some mc, closed, ⟨.party 0, .env, .normal, .reject⟩⟩ 3 3
              (by omega) (le_refl _) (.inl rfl) (le_refl _)
              (fun b K => (hop_sender rfl).trans ((hop_network rfl).trans (hop_sender rfl)))
              (fun b K => (hop_dummy 0 rfl).trans ((hop_sc rfl).trans (hop_dummy 0 rfl)))
        | _ => exact ignored (fun b K => hop_sender rfl) (fun b K => hop_dummy 0 rfl)

  /-- An order from A to the network -/
  theorem move_network (t : Moment A E) (hok : t.ok) (hd : t.msg.dst = .func) : SameMove t := by
    obtain ⟨a, z, sent, closed, ⟨src, dst, kind, p⟩⟩ := t
    subst hd
    obtain rfl : src = .adv := by simpa [Moment.ok] using hok
    cases p with
    | deliver ok =>
      by_cases h : closed = false ∧ ok = true ∧ sent.isSome
      · -- it works: Z gets m
        obtain ⟨rfl, rfl, hs⟩ := h
        obtain ⟨⟨m, c⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
        have hm : xor c (xor m c) = m := by cases m <;> cases c <;> rfl
        refine same_move ⟨a, z, some (m, c), true, ⟨.party 1, .env, .normal, .plain m⟩⟩ 4 2
          (by omega) (by omega) (.inl rfl) (by simp [Moment.spare]) (fun b K => ?_)
          (fun b K => (hop_sc rfl).trans (hop_dummy 1 rfl))
        refine (hop_network rfl).trans ((hop_receiver rfl).trans
          ((hop_network rfl).trans ((hop_receiver rfl).trans ?_)))
        show pr b _ _ ⟨.party 1, .env, .normal, .plain (xor c (xor m c))⟩ = _
        rw [hm]; rfl
      · -- it fails: Z gets an error
        refine same_move ⟨a, z, sent, true, ⟨.party 1, .env, .normal, .reject⟩⟩ 2 2
          (by omega) (le_refl _) (.inl rfl) (by simp [Moment.spare]) ?_ ?_ <;>
        cases closed <;> cases ok <;> cases sent <;> simp at h <;> intro b K
        all_goals first
          | exact (hop_network rfl).trans (hop_receiver rfl)
          | exact (hop_sc rfl).trans (hop_dummy 1 rfl)
    | _ =>                                      -- anything else is ignored
      exact same_move ⟨a, z, sent, closed, outgoing .func none⟩ 1 1 (le_refl _) (le_refl _)
        (.inl rfl) (le_refl _) (fun b K => hop_network (out := none) rfl)
        (fun b K => hop_sc (out := none) rfl)

  /-- Every message that does not go to Z -/
  theorem move (t : Moment A E) (hok : t.ok) (hd : t.msg.dst ≠ .env) : SameMove t := by
    cases h : t.msg.dst with
    | env => exact absurd h hd
    | adv => exact move_adv t hok h
    | party i => exact move_party t hok i h
    | func => exact move_network t hok h

  /-- With the same number of messages, the ideal world is at least as fast -/
  theorem real_le_ideal (b : Bool) (K : Nat) : ∀ t : Moment A E, t.ok →
      pr b K t.real t.msg ≤ pr b K t.ideal t.msg := by
    induction K using Nat.strongRecOn with
    | ind K ih =>
    intro t hok
    cases K with
    | zero => exact Rat.le_refl
    | succ k =>
    by_cases hd : t.msg.dst = .env
    · -- Z moves: it sees the same message in both worlds
      exact env_le (w := t.real) (w' := t.ideal) { E with state := t.z }
        t.msg hd fun z m hs hf =>
          ih k (by omega) { t with z := z, msg := m } (.inr (.inr ⟨hs, hf⟩))
    · -- somebody else moves
      obtain ⟨β, x, next, n, n', h1, h2, h, hr, hi⟩ := move t hok hd
      rw [hr, hi]
      exact Pr_bind_le _ _ _ _ _ fun r =>
        (ih _ (by omega) (next r) (h r).1).trans (more_messages (by omega) _ _)

  /-- With `spare` more messages, the real world catches up -/
  theorem ideal_le_real (b : Bool) (K : Nat) : ∀ t : Moment A E, t.ok →
      pr b K t.ideal t.msg ≤ pr b (K + t.spare) t.real t.msg := by
    induction K using Nat.strongRecOn with
    | ind K ih =>
    intro t hok
    cases K with
    | zero => exact (Pr_range _ _).1
    | succ k =>
    by_cases hd : t.msg.dst = .env
    · rw [Nat.add_right_comm k 1]
      exact env_le (w := t.ideal) (w' := t.real) { E with state := t.z }
        t.msg hd fun z m hs hf =>
          ih k (by omega) { t with z := z, msg := m } (.inr (.inr ⟨hs, hf⟩))
    · obtain ⟨β, x, next, n, n', h1, h2, h, hr, hi⟩ := move t hok hd
      rw [hr, hi]
      refine Pr_bind_le _ _ _ _ _ fun r => ?_
      have := (h r).2
      by_cases hk : n' ≤ k + 1
      · exact (ih _ (by omega) (next r) (h r).1).trans (more_messages (by omega) _ _)
      · rw [show k + 1 - n' = 0 by omega]     -- no messages left: no answer
        exact (Pr_range _ _).1

  /-! ## 7. Result -/

  /-- Use our machines as the meaning of UC, in this file only -/
  noncomputable local instance : UC.Abstract.UCSemantics := createUCSemantics P 2

  /-- The one-time pad over an authenticated channel is as good as a secure channel. Exactly:
  every Z gives each answer with the same probability in both worlds -/
  theorem otp_realizes_sc : UC.Abstract.UCRealizes π_OTP (ideal (F_SC len)) := by
    intro A
    refine ⟨simulator A, fun E b => ?_⟩
    -- the first photo: nothing sent, and Z starts
    let t : Moment A E := ⟨A.state, E.state, none, false, startMessage⟩
    have hr : world π_OTP A E = t.real := by
      simp only [world, Moment.real, realWith]
      congr
    show prRun (world π_OTP A E) startMessage (fun r => r.1 = some b) =
      prRun t.ideal startMessage (fun r => r.1 = some b)
    rw [hr]
    refine le_antisymm (ciSup_le fun K => ?_) (ciSup_le fun K => ?_)
    · refine le_trans ?_ (le_prRun K _ _ _)
      exact_mod_cast real_le_ideal b K t (.inl rfl)
    · refine le_trans ?_ (le_prRun (K + 4) _ _ _)
      exact_mod_cast ideal_le_real b K t (.inl rfl)

end Example2
