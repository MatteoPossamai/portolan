import Portolan.UC.Impl

/-! Attack: Z finds out which machine was silent.

    Real world: the party says nothing. Ideal world: the party calls F, and F says nothing.
    Z must see the same thing. The bug: the message that wakes Z carried the silent machine's name.
-/

set_option autoImplicit false

namespace Attacks.SilentMachine

  open UC.Impl

  /-- Never says anything -/
  def silent : Machine Bool 1 where
    State := Unit
    state := ()
    step s _ := pure (s, none)

  /-- Calls F for every message -/
  def caller : Machine Bool 1 where
    State := Unit
    state := ()
    step s _ := pure (s, some ⟨.party 0, .func, .normal, false⟩)

  /-- Calls the party, then answers 1 if it was woken up in the name of the party -/
  def Z : Machine Bool 1 where
    State := Unit
    state := ()
    step s m := pure (s, match m.kind with
      | .initial => some ⟨.env, .party 0, .normal, false⟩
      | _ => some ⟨.env, .env, .final (m.src = .party 0), false⟩)

  /-- The party is silent: Z answers 0 -/
  theorem party_silent : exec 50 ⟨fun _ => silent, silent⟩ silent Z = pure (some false) := rfl

  /-- F is silent: Z answers 0 too -/
  theorem func_silent : exec 50 ⟨fun _ => caller, silent⟩ silent Z = pure (some false) := rfl

  /-- For every two machines: when they are silent, what comes next is the same -/
  theorem silence_has_no_name {α : Type} {n : Nat} [Inhabited α] (e e' : Endpoint n) :
      outgoing (α := α) e none = outgoing e' none := rfl

end Attacks.SilentMachine
