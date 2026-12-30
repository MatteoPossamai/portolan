import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! Definition of concepts of Universal Composability (UC)
    Academic references:
    - Axioms and definitions: "Universal Composability is Robust Compilation" (UC is RC),
      §2.1 and §3.2.1, https://squera.github.io/pdf/uc-is-sc-j.pdf
    - UC itself: Canetti, https://eprint.iacr.org/2000/067.pdf
-/

set_option autoImplicit false
-- `[UCSemantics]` means "for any UC framework", so we do not want one global instance
set_option linter.concreteInstances false

namespace UC

  /-! Abstract namespace
    Contains definitions of axioms, and a high level of all the elements
    involved in the theorem, to form a pure view of the system as a whole
    without implementation details, useful for proofs
  -/
  namespace Abstract

    /-- What a UC framework must provide (UC is RC, Definition 1).
    The probabilities are those of the full run, however long it is -/
    class UCSemantics where
        Prot  : Type 1
        Adv   : Type 1
        Env   : Type 1
        Msg   : Type

        prExec  : Prot → Adv → Env → Bool → ℝ         -- Pr[Exec = b]: Z answers b
        prExecT : Prot → Adv → Env → List Msg → ℝ     -- Pr[ExecT = m]: Z saw exactly m

    open UCSemantics

    /-- π is as secure as F (UC is RC, Definition 2, perfect emulation).
    Both answers are compared, as in the paper. Here a run can also end without an answer, so the
    same probability for 1 does not give the same probability for 0 -/
    def UCRealizes [UCSemantics] (π F : Prot) : Prop :=
      ∀ A, ∃ S, ∀ Z b, prExec π A Z b = prExec F S Z b

    /-- The axioms of UC is RC, §3.2.1. Axiom 1 is not stated yet -/
    class UCAxioms extends UCSemantics where
        β : List Msg → Option Bool                 -- Extraction of the output Boolean
        canonical : List Msg → Env                 -- Canonical environment
        deterministic : Env → Prop                 -- "this Z uses no coins"

        /-- A probability is never negative. Not in the paper's list, because it is obvious -/
        prExecT_nonneg : ∀ p a z m, 0 ≤ prExecT p a z m

        /-- "The environment terminates the trace with the final bit, hence any prefix must have
        it" (§3.2.1, just before Axiom 2) -/
        trace_finished : ∀ p a z m, 0 < prExecT p a z m → β m ≠ none

        /-- The canonical environment uses no coins, so axiom 3 can be used on it too.
        The paper does not list it as an axiom -/
        canonical_deterministic : ∀ m, deterministic (canonical m)

        /-- Axiom 2: Pr[Exec = b] is the sum of Pr[ExecT = m] over all m with β m = b -/
        ax2 : ∀ p a z b,
          HasSum (fun m => if β m = some b then prExecT p a z m else 0) (prExec p a z b)

        /-- Axiom 3: the canonical environment is correct.
        It answers β m, not always 1 as the text of §3.2.1 says: the answer is the last message
        of m, so a Z that answers 1 can never produce an m that ends with 0.
        `β m = some b` only gives a name to the answer: by `trace_finished` there is always one -/
        ax3 : ∀ z m b, deterministic z → (∃ p a, 0 < prExecT p a z m) → β m = some b → ∀ p a,
          prExecT p a z m = prExecT p a (canonical m) m ∧
          prExecT p a (canonical m) m = prExec p a (canonical m) b

        /-- Axiom 4: deterministic environments are complete -/
        ax4 : ∀ A π S F, (∃ Z b, prExec π A Z b ≠ prExec F S Z b) →
          ∃ Zₙ, deterministic Zₙ ∧ ∃ b, prExec π A Zₙ b ≠ prExec F S Zₙ b

  end Abstract

end UC
