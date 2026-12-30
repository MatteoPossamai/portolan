import Portolan.Prob.Coin

/-! Definition of concepts of Universal Composability (UC)
    Academic references:
    - https://eprint.iacr.org/2000/067.pdf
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

    class UCSemantics where
        Prot  : Type 1
        Adv   : Type 1
        Env   : Type 1
        Msg   : Type

        exec  : Prot → Adv → Env → Rand (Option Bool)     -- Env final guess
        execT : Prot → Adv → Env → Rand (List Msg)        -- Produced trace from run

    open UCSemantics

    -- Pr[Exec(p, a, z) = 1]: how likely Z is to answer 1
    -- Used when comparing ideal and real world: the two probabilities must be the same
    def prOne [UCSemantics] (p : Prot) (a : Adv) (z : Env) : Rat :=
      Pr (exec p a z) (fun b => b = some true)

    def UCRealizes [UCSemantics] (π F : Prot) : Prop :=
      ∀ A, ∃ S, ∀ Z, prOne π A Z = prOne F S Z

    class UCAxioms extends UCSemantics where
        [decMsg : DecidableEq Msg]                 -- Messages can be compared
        β : List Msg -> Option Bool                -- Extraction of the output Boolean

        -- Axiom 2: Statement that outcomes of exec and execT are related
        -- Running execT and then reading its final bit is the same as running exec
        -- Stronger than the paper's version, which only compares the probabilities
        ax2 : ∀ p a z, β <$> execT p a z = exec p a z

        canonical: List Msg -> Env                 -- Canonical environment
        deterministic : Env -> Prop                -- "this Z uses no coins"; to be defined later
        -- Axiom 3: Environment correctness, for runs that finish (β m ≠ none)
        ax3 : ∀ z m, deterministic z -> (∃ p a, 0 < Pr (execT p a z) (fun l => l = m)) ->
          β m ≠ none -> ∀ p a,
            Pr (execT p a z) (fun l => l = m) = Pr (execT p a (canonical m)) (fun l => l = m) ∧
            Pr (execT p a (canonical m)) (fun l => l = m) =
              Pr (exec p a (canonical m)) (fun b => b = β m)

        -- Axiom 4: Deterministic Environment are Complete
        ax4: ∀ A π S F, (∃ Z, prOne π A Z ≠ prOne F S Z) ->
          ∃ Zₙ, deterministic Zₙ ∧ prOne π A Zₙ ≠ prOne F S Zₙ

  end Abstract

end UC
