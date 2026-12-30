import Portolan.UC.Abstract

/-! Attack: hide the difference between "Z answers 0" and "Z never answers".

    In both worlds Z never answers 1. In one it answers 0, in the other it gives no answer.
    Comparing only the answer 1 calls these worlds equal. The paper compares both answers
    (UC is RC, Definition 2).
-/

set_option autoImplicit false

namespace Attacks.NoAnswer

  open UC.Abstract

  /-- The smallest UC framework with this problem. Protocol `true`: Z always answers 0.
  Protocol `false`: Z never answers -/
  @[instance_reducible]
  noncomputable def toy : UCSemantics where
    Prot := ULift Bool
    Adv := PUnit
    Env := PUnit
    Msg := Unit
    prExec p _ _ b := if p.down ∧ b = false then 1 else 0
    prExecT _ _ _ _ := 0

  /-- The two worlds are different -/
  theorem not_realizes : ¬ @UCRealizes toy ⟨true⟩ ⟨false⟩ := by
    intro h
    obtain ⟨S, hS⟩ := h ⟨⟩
    have h0 : (if true = true ∧ false = false then (1 : ℝ) else 0) =
        if false = true ∧ false = false then 1 else 0 := hS ⟨⟩ false
    simp at h0

end Attacks.NoAnswer
