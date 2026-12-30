import Portolan.Prob.Coin

/-! Definition of concepts of Universal Composability (UC)
    Academic references:
    - Axioms and definitions: "Universal Composability is Robust Compilation" (UC is RC),
      §2.1 and §3.2.1, https://squera.github.io/pdf/uc-is-sc-j.pdf
    - UC itself: Canetti, https://eprint.iacr.org/2000/067.pdf
-/

set_option autoImplicit false

namespace UC

  /-! Abstract namespace
    Contains definitions of axioms, and a high level of all the elements
    involved in the theorem, to form a pure view of the system as a whole
    without implementation details, useful for proofs
  -/
  namespace Abstract

    open Prob

    /-- What a UC framework must provide (UC is RC, Definition 1) -/
    class UCSemantics where
        Prot  : Type 1
        Adv   : Type 1
        Env   : Type 1
        Msg   : Type

        exec  : Prot → Adv → Env → Rand (Option Bool)     -- Env final guess
        execT : Prot → Adv → Env → Rand (List Msg)        -- Produced trace from run

    open UCSemantics

    /-- Pr[Exec(p, a, z) = b]: how likely Z is to answer b
    Used when comparing ideal and real world: the two probabilities must be the same -/
    def prAnswer [UCSemantics] (p : Prot) (a : Adv) (z : Env) (b : Bool) : Rat :=
      Pr (exec p a z) (fun r => r = some b)

    /-- π is as secure as F (UC is RC, Definition 2, perfect emulation).
    Both answers are compared. Here a run can also end without an answer (`none`), so the same
    probability for 1 does not give the same probability for 0 -/
    def UCRealizes [UCSemantics] (π F : Prot) : Prop :=
      ∀ A, ∃ S, ∀ Z b, prAnswer π A Z b = prAnswer F S Z b

    /-- The axioms of UC is RC, §3.2.1. Axiom 1 is not stated yet -/
    class UCAxioms extends UCSemantics where
        [decMsg : DecidableEq Msg]                 -- Messages can be compared
        β : List Msg → Option Bool                 -- Extraction of the output Boolean

        /-- Axiom 2: running execT and then reading its final bit is the same as running exec.
        Stronger than the paper's version, which only compares the probabilities -/
        ax2 : ∀ p a z, β <$> execT p a z = exec p a z

        canonical : List Msg → Env                 -- Canonical environment
        deterministic : Env → Prop                 -- "this Z uses no coins"

        /-- The canonical environment uses no coins, so axiom 3 can be used on it too.
        The paper does not list it as an axiom -/
        canonical_deterministic : ∀ m, deterministic (canonical m)

        /-- Axiom 3: the canonical environment is correct.
        It answers β m, not always 1 as the text of §3.2.1 says: the answer is the last message
        of m, so a Z that answers 1 can never produce an m that ends with 0.
        Extra condition, not in the paper: the run finishes (β m ≠ none) -/
        ax3 : ∀ z m, deterministic z → (∃ p a, 0 < Pr (execT p a z) (fun l => l = m)) →
          β m ≠ none → ∀ p a,
            Pr (execT p a z) (fun l => l = m) = Pr (execT p a (canonical m)) (fun l => l = m) ∧
            Pr (execT p a (canonical m)) (fun l => l = m) =
              Pr (exec p a (canonical m)) (fun b => b = β m)

        /-- Axiom 4: deterministic environments are complete -/
        ax4 : ∀ A π S F, (∃ Z b, prAnswer π A Z b ≠ prAnswer F S Z b) →
          ∃ Zₙ, deterministic Zₙ ∧ ∃ b, prAnswer π A Zₙ b ≠ prAnswer F S Zₙ b

  end Abstract

end UC
