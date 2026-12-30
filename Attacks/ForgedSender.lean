import Portolan.Protocols.Gadgets

/-! Attack: the attacker lies about its name.

    It writes to the authenticated channel F_AUTH as if it was party 0, then asks for the delivery.
    Party 1 must not receive a message that party 0 never sent.
    The bug: `src` was the name written by the machine, not the real sender.
-/

set_option autoImplicit false

namespace Attacks.ForgedSender

  open UC.Impl Protocols

  abbrev P := Packet Bool Unit Unit

  /-- Sends "true" in the name of party 0. When F leaks it back, asks for the delivery -/
  def forger : Machine P 2 where
    State := Unit
    state := ()
    step s m := pure (s, match m.payload with
      | .empty => send (.party 0) .func (.plain true)
      | _ => send .adv .func (.deliver true))

  /-- Never gives an input to party 0. Answers 1 if party 1 receives "true" anyway -/
  def Z : Machine P 2 where
    State := Unit
    state := ()
    step s m := pure (s, match m.kind with
      | .initial => send .env .adv .empty
      | _ => some ⟨.env, .env, .final (m.src = .party 1 ∧ m.payload = .plain true), .empty⟩)

  /-- The forged message is not delivered: Z answers 0 -/
  theorem not_delivered : exec 50 (ideal F_AUTH) forger Z = pure (some false) := rfl

  /-- For every machine and message: what leaves has the real sender, or is silence -/
  theorem sender_is_real {α : Type} {n : Nat} [Inhabited α] (e : Endpoint n)
      (out : Option (Message α n)) :
      (outgoing e out).src = e ∨ outgoing e out = outgoing e none := by
    cases h : out.filter (fun sent => allowed e sent.dst) with
    | none => right; simp only [outgoing, h]; rfl
    | some x => left; simp only [outgoing, h]

end Attacks.ForgedSender
