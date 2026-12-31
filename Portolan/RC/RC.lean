import Portolan.UC.Abstract

/-! Definition of concepts of Robust Compilation (RC): a compiler is secure if it gives attackers
    no new power.
    Academic reference: "Universal Composability is Robust Compilation" (UC is RC),
    §2.2 and §3.2.1, https://squera.github.io/pdf/uc-is-sc-j.pdf
-/

set_option autoImplicit false
-- `[UCAxioms]` means "for any UC framework", so we do not want one global instance
set_option linter.concreteInstances false

namespace RC

  universe u

  /-- What a language must provide (UC is RC, §2.2) -/
  structure Lang (Msg : Type) where
    Prog  : Type u                              -- programs
    Ctx   : Type u                              -- attackers
    Whole : Type u                              -- a program linked with an attacker
    link     : Ctx → Prog → Whole               -- A ⊲⊳ P
    produces : Whole → List Msg → ℝ → Prop      -- W ⇝ (m, ρ): W makes trace m with probability ρ

  /-- Everything that W can do: its traces, with their probabilities (UC is RC, §2.2).
  Difference: the traces of the paper can be infinite, here they are all finite -/
  def Behav {Msg : Type} (L : Lang Msg) (W : L.Whole) : Set (List Msg × ℝ) :=
    { (m, ρ) : List Msg × ℝ | L.produces W m ρ }

  /-- The compiler is secure (UC is RC, Definition 4): whatever an attacker does to the compiled
  program, some attacker can already do to the source program.
  `none`: the compiler is not defined on that program, and nothing is asked -/
  def RHP {Msg : Type} (S T : Lang Msg) (compiler : S.Prog → Option T.Prog) : Prop :=
    ∀ SP TP, compiler SP = some TP →
      ∀ TA, ∃ SA, Behav T (T.link TA TP) = Behav S (S.link SA SP)

  open UC.Abstract UCSemantics UCAxioms

  /-- UC seen as a language. `produces` is Axiom 1 (UC is RC, §3.2.1): the canonical Z replays
  the trace m, and ρ is the probability that it sees exactly m -/
  abbrev UCLang [UCAxioms] : Lang Msg where
    Prog  := Prot
    Ctx   := Adv
    Whole := Adv × Prot
    link A P := (A, P)
    produces W m ρ := prExecT W.2 W.1 (canonical m) m = ρ ∧ 0 < ρ

  /-- Step 1, RC side: same behaviour = same probability for every trace, with the canonical Z.
  This is where Axiom 1 is used (it is inside `UCLang.produces`) -/
  theorem behav_eq_iff [UCAxioms] (π F : Prot) (A S : Adv) :
      Behav UCLang (UCLang.link A π) = Behav UCLang (UCLang.link S F) ↔
        ∀ m, prExecT π A (canonical m) m = prExecT F S (canonical m) m := by
    constructor
    · intro h m
      -- Same behaviour: a pair (m, ρ) is possible on the left exactly when it is on the right
      have same : ∀ ρ, (prExecT π A (canonical m) m = ρ ∧ 0 < ρ) ↔
          (prExecT F S (canonical m) m = ρ ∧ 0 < ρ) := fun ρ => Set.ext_iff.mp h (m, ρ)
      by_cases hπ : 0 < prExecT π A (canonical m) m
      · -- m is possible on the left, so it is on the right, with the same probability
        exact ((same _).mp ⟨rfl, hπ⟩).1.symm
      · by_cases hF : 0 < prExecT F S (canonical m) m
        · -- m is possible on the right, so it is on the left, with the same probability
          exact ((same _).mpr ⟨rfl, hF⟩).1
        · -- m is impossible on both sides: both probabilities are 0
          have zπ := le_antisymm (not_lt.mp hπ) (prExecT_nonneg π A (canonical m) m)
          have zF := le_antisymm (not_lt.mp hF) (prExecT_nonneg F S (canonical m) m)
          rw [zπ, zF]
    · intro h
      ext ⟨m, ρ⟩
      -- Open the definitions: both sides now talk about `prExecT`, and `h` says they are equal
      simp only [Behav, Set.mem_ofPred_eq, h]

  /-- Step 2, UC side: same final bit for every Z = same probability for every trace, with the
  canonical Z. This is where Axioms 2, 3 and 4 are used -/
  theorem prExec_eq_iff [UCAxioms] (π F : Prot) (A S : Adv) :
      (∀ Z b, prExec π A Z b = prExec F S Z b) ↔
        ∀ m, prExecT π A (canonical m) m = prExecT F S (canonical m) m := by
    constructor
    · intro h m
      by_cases hp : ∃ p a, 0 < prExecT p a (canonical m) m
      · -- m can happen, so it has a final bit b
        obtain ⟨p, a, hpa⟩ := hp
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (trace_finished p a _ m hpa)
        -- Axiom 3: for the canonical Z, probability of the trace m = probability of the bit b
        have bridge := ax3 (canonical m) m b (canonical_deterministic m) ⟨p, a, hpa⟩ hb
        -- trace (π, A) = bit (π, A) = bit (F, S) = trace (F, S)
        calc prExecT π A (canonical m) m
            = prExec π A (canonical m) b := (bridge π A).2
          _ = prExec F S (canonical m) b := h (canonical m) b
          _ = prExecT F S (canonical m) m := (bridge F S).2.symm
      · -- m can never happen: both probabilities are 0
        have zero : ∀ p a, prExecT p a (canonical m) m = 0 := fun p a =>
          le_antisymm (not_lt.mp fun pos => hp ⟨p, a, pos⟩) (prExecT_nonneg p a _ m)
        rw [zero, zero]
    · intro h
      -- By contradiction, as in the paper: suppose that some Z sees a difference
      by_contra hdiff
      push Not at hdiff
      -- Axiom 4: then a Z without coins, Zₙ, sees a difference too
      obtain ⟨Zₙ, hdet, b, hne⟩ := ax4 A π S F hdiff
      apply hne
      -- But every trace that ends with b has the same probability on both sides, with Zₙ
      have traces : ∀ m, β m = some b → prExecT π A Zₙ m = prExecT F S Zₙ m := by
        intro m hb
        by_cases hp : ∃ p a, 0 < prExecT p a Zₙ m
        · -- m can happen. Axiom 3: we can replace Zₙ with the canonical Z, and there `h` applies
          have bridge := ax3 Zₙ m b hdet hp hb
          calc prExecT π A Zₙ m
              = prExecT π A (canonical m) m := (bridge π A).1
            _ = prExecT F S (canonical m) m := h m
            _ = prExecT F S Zₙ m := (bridge F S).1.symm
        · -- m can never happen: both probabilities are 0
          have zero : ∀ p a, prExecT p a Zₙ m = 0 := fun p a =>
            le_antisymm (not_lt.mp fun pos => hp ⟨p, a, pos⟩) (prExecT_nonneg p a _ m)
          rw [zero, zero]
      -- Axiom 2: the probability of b is the sum over those traces, so it is the same too
      have terms : (fun m => if β m = some b then prExecT π A Zₙ m else 0) =
          fun m => if β m = some b then prExecT F S Zₙ m else 0 := by
        funext m
        split_ifs with hb
        · exact traces m hb
        · rfl
      have sumπ := ax2 π A Zₙ b
      rw [terms] at sumπ
      exact sumπ.unique (ax2 F S Zₙ b)

  /-- UC and RC are the same thing for UCLang (UC is RC, §3.2.2, Theorem 1): the compiler is secure
  exactly when every compiled protocol π realizes its functionality F.
  Both sides say "same probability for every trace, with the canonical Z" (steps 1 and 2), so the
  simulator of UC and the source attacker of RC are the same S -/
  theorem rhp_iff_uc [UCAxioms] (c : UCLang.Prog → Option UCLang.Prog) :
      RHP UCLang UCLang c ↔ ∀ F π, c F = some π → UCRealizes π F := by
    constructor
    · -- RHP → UC: the source attacker S is the simulator
      intro h F π hc A
      obtain ⟨S, hS⟩ := h F π hc A
      exact ⟨S, (prExec_eq_iff π F A S).mpr ((behav_eq_iff π F A S).mp hS)⟩
    · -- UC → RHP: the simulator S is the source attacker
      intro h F π hc A
      obtain ⟨S, hS⟩ := h F π hc A
      exact ⟨S, (behav_eq_iff π F A S).mpr ((prExec_eq_iff π F A S).mp hS)⟩

end RC
