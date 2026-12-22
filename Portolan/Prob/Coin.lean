set_option autoImplicit false

namespace Prob

  abbrev Rand (β : Type) : Type := StateM (Nat × Nat) β

  /- Flips a coin, and works as a source of randomness
    Usage:
      let b1 ← coin
      let b2 ← coin
  -/
  def coin : Rand Bool := do
    let (t, p) : Nat × Nat ← get     -- read tape and pointer
    set (t, p + 1)                   -- move pointer
    pure (Nat.testBit t p)

end Prob
