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

  /-- UC is RC for UCLang, Theorem 1 -/
  theorem rhp_iff_uc [UCAxioms] (c : UCLang.Prog → Option UCLang.Prog) :
      RHP UCLang UCLang c ↔ ∀ F π, c F = some π → UCRealizes π F := by
      constructor
      · intro h F π hc A        -- RHP → UC
        sorry
      · intro h F π hc A        -- UC → RHP
        sorry

end RC
