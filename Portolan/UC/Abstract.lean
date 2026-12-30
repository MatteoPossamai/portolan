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

    abbrev Tape := Nat   -- t < 2^coins, bit i = coin flip i

    class UCSemantics where
        Prot  : Type 1
        Adv   : Type 1
        Env   : Type 1
        Msg   : Type
        coins : Nat -- count of bits

        exec  : Prot → Adv → Env → Tape → Option Bool     -- Env final guess
        execT : Prot → Adv → Env → Tape → List Msg -- Produced trace from run

    open UCSemantics

    -- Used when comparing ideal and real world, meaning that the final probabilities are the same
    -- In case the world compared are the same, then might just use the same t
    def ones [UCSemantics] (p : Prot) (a : Adv) (z : Env) : Nat :=
      (List.range (2 ^ coins)).countP (fun t => exec p a z t == some true)

    def UCRealizes [UCSemantics] (π F : Prot) : Prop :=
      ∀ A, ∃ S, ∀ Z, ones π A Z = ones F S Z

    class UCAxioms extends UCSemantics where
        β : List Msg -> Option Bool                -- Extraction of the output Boolean

        -- Axiom 2: Statement that outcomes of exec and execT are related
        -- Stated per fixed tape (no randomness left); implies the paper's version
        -- Axiom binds final bit of the trace execT with the bit of exec with same parameters
        ax2 : ∀ p a z t, β (execT p a z t) = exec p a z t

        canonical: List Msg -> Env                 -- Canonical environment
        deterministic : Env -> Prop                -- "this Z uses no coins"; to be defined later
        -- Axiom 3: Environment correctness, for runs that finish (β m ≠ none)
        ax3 : ∀ z m, deterministic z -> (∃ p a t, execT p a z t = m) -> β m ≠ none ->
          ∀ p a t, (execT p a z t = m ↔ execT p a (canonical m) t = m) ∧
            (exec p a (canonical m) t = β m ↔ execT p a (canonical m) t = m)

        -- Axiom 4: Deterministic Environment are Complete
        ax4: ∀ A π S F, (∃ Z, ones π A Z ≠ ones F S Z) ->
          ∃ Zₙ, deterministic Zₙ ∧ ones π A Zₙ ≠ ones F S Zₙ

  end Abstract

end UC
