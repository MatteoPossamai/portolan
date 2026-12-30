import Portolan.UC.Abstract
import Portolan.Prob.Coin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators

/-! How UC runs: machines that send messages, and the proofs of axioms 2-4.

    The axioms come from "Universal Composability is Robust Compilation", §3.2.1:
    https://squera.github.io/pdf/uc-is-sc-j.pdf
-/

set_option autoImplicit false

namespace UC

  namespace Impl

    /-- The name of a machine in the World -/
    inductive Endpoint (n : Nat) where
      | party (i : Fin n)
      | func
      | adv
      | env
      deriving Repr, DecidableEq

    /-- What a message is for -/
    inductive MsgKind where
      | initial              -- starts the run
      | normal
      | wake                 -- the machine that ran said nothing, so Z goes on
      | final (b : Bool)     -- Z's answer: the bit exists only when final
      deriving Repr, DecidableEq

    /-- One message. What a machine writes in `src` is ignored: `run` puts the real sender -/
    structure Message (α : Type) (n : Nat) where
      src : Endpoint n
      dst : Endpoint n
      kind : MsgKind
      payload : α
      deriving Repr, DecidableEq

    /-- Anything that runs: a party of π, F, A, S or Z.
    Plays the role of an interactive Turing machine (ITM) in the paper -/
    structure Machine (α : Type) (n : Nat) where
      State : Type
      state : State

      /-- Reads one message, may send one. `Rand`: it can flip coins (see Prob/Coin.lean) -/
      step : State → Message α n → Prob.Rand (State × Option (Message α n))

    /-- All the machines of a run, with their current state -/
    structure World (α : Type) (n : Nat) where
      parties : Fin n → Machine α n
      func : Machine α n
      adv : Machine α n
      env : Machine α n
      corruptedSet : Fin n → Bool

    /-- A protocol: its parties, and the service `func` that they can use -/
    structure Prot (α : Type) (n : Nat) where
      parties : Fin n → Machine α n
      func : Machine α n

    /-- Who really gets a message for `dst`: the attacker, if that party is corrupted -/
    def resolve {α : Type} {n : Nat} (w : World α n) (dst : Endpoint n) : Endpoint n :=
      match dst with
        | .party idx => if w.corruptedSet idx then Endpoint.adv else Endpoint.party idx
        | other => other

    /-- The machine called `dst` -/
    def getMachine {α : Type} {n : Nat} (w : World α n) (dst : Endpoint n) : Machine α n :=
      match dst with
        | .party idx => w.parties idx
        | .adv => w.adv
        | .env => w.env
        | .func => w.func

    /-- Replaces the machine called `endp` -/
    def setMachine {α : Type} {n : Nat} (w : World α n) (endp : Endpoint n)
        (m : Machine α n) : World α n :=
      match endp with
        | .party idx => { w with parties := fun j => if j = idx then m else w.parties j }
        | .adv => { w with adv := m }
        | .env => { w with env := m }
        | .func => { w with func := m }

    /-- Who may write to whom. Without this rule, two parties could talk without the attacker
    seeing it, and Z could skip the parties. The paper lists the channels of F only for its
    example (UC is RC, §6.2.1, Listing 2), and gives no general rule: this one is our choice -/
    def allowed {n : Nat} : Endpoint n → Endpoint n → Bool
      | .party _, .party _ => false       -- parties must go through F
      | .env, .func => false              -- Z talks to F only through the parties
      | .func, .env => false
      | _, _ => true

    /-- What Z sees of a round: both messages if Z ran, nothing otherwise -/
    def zView {α : Type} {n : Nat} (e : Endpoint n)
        (inp out : Message α n) : List (Message α n) :=
      match e with
        | .env => List.cons inp [out]
        | _  => []

    /-- What really leaves machine e, when it says `out`:
    - silence, or a message that is not allowed: control goes back to Z. `src` is always Z, never
      `e`: otherwise Z could see which machine was silent, and tell the two worlds apart
    - anything else: the message, with its real sender, so no machine can lie about its name -/
    def outgoing {α : Type} {n : Nat} [Inhabited α] (e : Endpoint n)
        (out : Option (Message α n)) : Message α n :=
      match out.filter (fun sent => allowed e sent.dst) with
      | none => { src := .env, dst := .env, kind := .wake, payload := default }
      | some sent => { sent with src := e }

    /-- Runs the world from one message, for at most the given number of messages.
    Gives the answer of Z (none: not reached) and the messages that Z saw -/
    def run {α : Type} {n : Nat} [Inhabited α] :
        Nat → World α n → Message α n → Prob.Rand (Option Bool × List (Message α n))
      | 0, _, _ => do                                   -- out of fuel
          pure (none, [])
      | k + 1, w, msg => do                             -- deliver msg
          let e : Endpoint n := resolve w msg.dst
          let m : Machine α n := getMachine w e
          let (s', out) ← m.step m.state msg            -- run the machine
          let w' : World α n := setMachine w e { m with state := s' }
          let next : Message α n := outgoing e out
          match e, next.kind with
          | .env, .final b => pure (b, [msg, next])
          | _, _ =>
              let (b, rest) ← run k w' next
              pure (b, zView e msg next ++ rest)

    /-- The first message of every run -/
    def startMessage {α : Type} {n : Nat} [Inhabited α] : Message α n := {
          src := .env,
          dst := .env,
          kind := .initial,
          payload := default
        }

    /-- Nobody is corrupted, for now -/
    def corruptedSet {n : Nat} : Fin n → Bool := fun _ => false

    /-- The world at the start of a run -/
    def world {α : Type} {n : Nat} (prot : Prot α n) (adv : Machine α n) (env : Machine α n) :
        World α n := {
          parties := prot.parties,
          func := prot.func,
          adv := adv,
          env := env,
          corruptedSet := corruptedSet }

    /-- The answer of Z in a run of at most k messages. To try examples: security is defined by
    `prExec`, which never cuts a run.
    `<$>` changes the result of a random run: here it keeps one half of the pair -/
    def exec {α : Type} {n : Nat} [Inhabited α] (k : Nat) (prot : Prot α n) (adv : Machine α n)
        (env : Machine α n) : Prob.Rand (Option Bool) :=
      Prod.fst <$> run k (world prot adv env) startMessage

    /-- The messages that Z saw in a run of at most k messages -/
    def execT {α : Type} {n : Nat} [Inhabited α] (k : Nat) (prot : Prot α n) (adv : Machine α n)
        (env : Machine α n) : Prob.Rand (List (Message α n)) :=
      Prod.snd <$> run k (world prot adv env) startMessage

    /-- Probability of an event over a run that is never cut: the limit of the probabilities with
    at most k messages. A fixed k would let Z tell two worlds apart by counting messages -/
    noncomputable def prRun {α : Type} {n : Nat} [Inhabited α] (w : World α n)
        (msg : Message α n) (G : Option Bool × List (Message α n) → Bool) : ℝ :=
      ⨆ k : Nat, (Prob.Pr (run k w msg) G : ℝ)

    /-- Pr[Exec(Z, A, π) = b] in the paper: Z answers b -/
    noncomputable def prExec {α : Type} {n : Nat} [Inhabited α] (p : Prot α n)
        (a z : Machine α n) (b : Bool) : ℝ :=
      prRun (world p a z) startMessage (fun r => r.1 = some b)

    /-- Pr[ExecT(Z, A, π) = m] in the paper: the run finishes, and m is what Z saw -/
    noncomputable def prExecT {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (p : Prot α n)
        (a z : Machine α n) (m : List (Message α n)) : ℝ :=
      prRun (world p a z) startMessage (fun r => r.1.isSome && r.2 = m)

    /-- UC, with our machines -/
    @[instance_reducible]
    noncomputable def createUCSemantics (α : Type) (n : Nat) [Inhabited α] [DecidableEq α] :
        UC.Abstract.UCSemantics where
      Prot := Prot α n
      Adv := Machine α n
      Env := Machine α n
      Msg := Message α n
      prExec := prExec
      prExecT := prExecT

    /-- β in the paper: the answer written at the end of a trace, if any -/
    def beta {α : Type} {n : Nat} (list : List (Message α n)) : Option Bool :=
      match list.getLast? with
        | none => none
        | some message =>
          match message.kind with
            | .final b => b
            | _ => none

    /-- Messages put in front of a trace do not change its answer -/
    theorem beta_zView {α : Type} {n : Nat} (e : Endpoint n) (inp out : Message α n)
        (l : List (Message α n))
        (hout : ∀ b : Bool, e = .env → out.kind ≠ .final b) :
        beta (zView e inp out ++ l) = beta l := by
      cases e with
      | env =>                          -- Z ran: two messages added in front
        cases l with
        -- nothing after: out is last, and hout says it is not a final
        | nil => cases hk : out.kind <;> simp_all [zView, beta]
        -- something after: the last message stays the same
        | cons y ys => simp [zView, beta, List.getLast?_cons_cons]
      | _ => rfl                        -- not Z: nothing added

    /-- What happens after Z took its step: s' is its new state, out what it sent -/
    def afterEnv {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n) (E : Machine α n)
        (msg : Message α n) (s' : E.State) (out : Option (Message α n)) :
        Prob.Rand (Option Bool × List (Message α n)) :=
      match (outgoing .env out).kind with
      | .final b => pure (some b, [msg, outgoing .env out])
      | _ => (fun r => (r.1, msg :: outgoing .env out :: r.2)) <$>
          run k { w with env := { E with state := s' } } (outgoing .env out)

    /-- A round where Z runs: Z takes its step, then `afterEnv` -/
    theorem run_env {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (hr : resolve w msg.dst = .env) :
        run (k + 1) { w with env := E } msg =
          E.step E.state msg >>= fun r => afterEnv k w E msg r.1 r.2 := by
      have hr' : resolve { w with env := E } msg.dst = .env := hr
      simp only [run]
      rw [hr']
      refine congrArg (E.step E.state msg >>= ·) (funext fun r => ?_)
      obtain ⟨s', out⟩ := r
      simp only [afterEnv]
      cases (outgoing .env out).kind <;> rfl

    /-- What left Z is always allowed, so sending it again changes nothing -/
    theorem outgoing_outgoing {α : Type} {n : Nat} [Inhabited α] (out : Option (Message α n)) :
        outgoing .env (some (outgoing .env out)) = outgoing .env out := by
      cases h : out.filter (fun sent => allowed .env sent.dst) with
      | none => simp only [outgoing, h]; rfl
      | some x =>
        have hx : allowed .env x.dst = true := (Option.filter_eq_some_iff.mp h).2
        simp only [outgoing, h]
        simp [Option.filter, hx]

    /-- A round where Z does not run: same thing happens for every environment E,
    and for every number of messages left k.
    x is what the round gives: the new world, and the next message -/
    theorem run_other {α : Type} {n : Nat} [Inhabited α] (w : World α n)
        (msg : Message α n) (hr : resolve w msg.dst ≠ .env) :
        ∃ (β : Type) (x : Prob.Rand β) (w' : β → World α n) (next : β → Message α n),
          ∀ (k : Nat) (E : Machine α n), run (k + 1) { w with env := E } msg =
            x >>= fun r => run k { w' r with env := E } (next r) := by
      generalize he : resolve w msg.dst = e at hr
      refine ⟨_, (getMachine w e).step (getMachine w e).state msg,
        fun r => setMachine w e { getMachine w e with state := r.1 },
        fun r => outgoing e r.2,
        fun k E => ?_⟩
      have he' : resolve { w with env := E } msg.dst = e := he
      simp only [run]
      rw [he']
      cases e with
      | env => exact absurd rfl hr
      | _ =>
        refine congrArg (_ >>= ·) (funext fun r => ?_)
        exact bind_pure _

    /-- `run` gives a bit and a trace: the bit is always the one at the end of the trace -/
    theorem run_beta {α : Type} {n : Nat} [Inhabited α] :
        ∀ (k : Nat) (w : World α n) (msg : Message α n),
          Prob.Always (run k w msg) (fun r => beta r.2 = r.1) := by
      intro k
      induction k with
      | zero => intro w msg; rfl
      | succ k ih =>
        intro w msg
        by_cases hr : resolve w msg.dst = .env
        · rw [show run (k + 1) w msg = _ from run_env k w w.env msg hr]
          refine Prob.Always_bind _ _ _ fun r => ?_
          unfold afterEnv
          split
          · rename_i b hb                    -- Z gave its final bit
            simp [Prob.Always, pure, beta, hb]
          · rename_i hf                      -- Z goes on
            refine Prob.Always_map _ _ _ (Prob.Always_mono _ _ _ (fun q hq => ?_) (ih _ _))
            exact (beta_zView .env msg (outgoing .env r.2) q.2 (fun b _ => hf b)).trans hq
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [show run (k + 1) w msg = _ from h k w.env]
          exact Prob.Always_bind _ _ _ fun r => ih _ _

    /-! Runs that are never cut -/

    /-- More steps never make an event less likely, if it needs a finished run -/
    theorem run_mono {α : Type} {n : Nat} [Inhabited α] :
        ∀ (k : Nat) (w : World α n) (msg : Message α n)
        (G : Option Bool × List (Message α n) → Bool), (∀ l, G (none, l) = false) →
        Prob.Pr (run k w msg) G ≤ Prob.Pr (run (k + 1) w msg) G := by
      intro k
      induction k with
      | zero =>
        intro w msg G hG
        have : Prob.Pr (run 0 w msg) G = 0 := by simp [run, pure, Prob.Pr, hG]
        rw [this]; exact (Prob.Pr_range _ _).1
      | succ k ih =>
        intro w msg G hG
        by_cases hr : resolve w msg.dst = .env
        · rw [show run (k + 1) w msg = _ from run_env k w w.env msg hr,
            show run (k + 1 + 1) w msg = _ from run_env (k + 1) w w.env msg hr]
          refine Prob.Pr_bind_le _ _ _ _ _ fun r => ?_
          unfold afterEnv
          split
          · exact Rat.le_refl
          · rw [Prob.Pr_map, Prob.Pr_map]; exact ih _ _ _ (fun l => hG _)
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [show run (k + 1) w msg = _ from h k w.env,
            show run (k + 1 + 1) w msg = _ from h (k + 1) w.env]
          exact Prob.Pr_bind_le _ _ _ _ _ fun r => ih _ _ _ hG

    /-- Needed for the limit to exist: the probabilities never go above 1 -/
    theorem run_bdd {α : Type} {n : Nat} [Inhabited α] (w : World α n) (msg : Message α n)
        (G : Option Bool × List (Message α n) → Bool) :
        BddAbove (Set.range fun k : Nat => (Prob.Pr (run k w msg) G : ℝ)) :=
      ⟨1, by
        rintro _ ⟨k, rfl⟩
        show (Prob.Pr (run k w msg) G : ℝ) ≤ 1
        exact_mod_cast (Prob.Pr_range (run k w msg) G).2⟩

    /-- A run of at most k messages is never more likely to succeed than the full run -/
    theorem le_prRun {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (msg : Message α n) (G : Option Bool × List (Message α n) → Bool) :
        (Prob.Pr (run k w msg) G : ℝ) ≤ prRun w msg G := le_ciSup (run_bdd w msg G) k

    /-- The probabilities with at most k messages get as close as we want to `prRun` -/
    theorem prRun_tendsto {α : Type} {n : Nat} [Inhabited α] (w : World α n) (msg : Message α n)
        (G : Option Bool × List (Message α n) → Bool) (hG : ∀ l, G (none, l) = false) :
        Filter.Tendsto (fun k : Nat => (Prob.Pr (run k w msg) G : ℝ)) Filter.atTop
          (nhds (prRun w msg G)) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => by
        exact_mod_cast run_mono k w msg G hG) (run_bdd w msg G)

    /-- What is possible is already possible in some run of at most k messages -/
    theorem exists_run_pos {α : Type} {n : Nat} [Inhabited α] (w : World α n) (msg : Message α n)
        (G : Option Bool × List (Message α n) → Bool) (h : 0 < prRun w msg G) :
        ∃ k : Nat, 0 < Prob.Pr (run k w msg) G := by
      obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup h
      exact ⟨k, by exact_mod_cast hk⟩

    /-- Same probability for every k, same probability for the run that is never cut -/
    theorem prRun_congr {α : Type} {n : Nat} [Inhabited α] {w w' : World α n}
        {msg : Message α n} {G G' : Option Bool × List (Message α n) → Bool}
        (h : ∀ k : Nat, Prob.Pr (run k w msg) G = Prob.Pr (run k w' msg) G') :
        prRun w msg G = prRun w' msg G' :=
      iSup_congr fun k => by rw [h k]

    /-- The probability of a trace is never negative -/
    theorem prExecT_nonneg {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (p : Prot α n)
        (a z : Machine α n) (m : List (Message α n)) : 0 ≤ prExecT p a z m :=
      le_trans (by exact_mod_cast (Prob.Pr_range _ _).1) (le_prRun 0 _ _ _)

    /-- A trace that can happen always contains the answer of Z -/
    theorem trace_finished {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (p : Prot α n)
        (a z : Machine α n) (m : List (Message α n)) (h : 0 < prExecT p a z m) :
        beta m ≠ none := by
      intro hm
      obtain ⟨k, hk⟩ := exists_run_pos _ _ _ h
      rw [Prob.Pr_zero _ _ (Prob.Always_mono _ _ _ (fun r hr => ?_) (run_beta _ _ _))] at hk
      · exact absurd hk (by decide)
      · by_cases h2 : r.2 = m
        · rw [h2, hm] at hr; simp [← hr]
        · simp [h2]

    /-! Axiom 2: the answer is the last message of the trace -/

    /-- If the trace m contains the answer b, "the trace is m" and "the answer is b and the trace
    is m" are the same event. Otherwise the second one never happens -/
    theorem prRun_answer_trace {α : Type} {n : Nat} [Inhabited α] [DecidableEq α]
        (w : World α n) (msg : Message α n) (b : Bool) (m : List (Message α n)) :
        prRun w msg (fun r => decide (r.1 = some b) && decide (r.2 = m)) =
          if beta m = some b then prRun w msg (fun r => r.1.isSome && decide (r.2 = m)) else 0 := by
      split
      · rename_i hm
        refine prRun_congr fun k => Prob.Pr_congr _ _ _
          (Prob.Always_mono _ _ _ (fun r hr => ?_) (run_beta _ _ _))
        by_cases h2 : r.2 = m
        · rw [h2, hm] at hr; simp [← hr]
        · simp [h2]
      · rename_i hm
        have h0 : ∀ k : Nat, (Prob.Pr (run k w msg)
            (fun r => decide (r.1 = some b) && decide (r.2 = m)) : ℝ) = 0 := fun k => by
          rw [Prob.Pr_zero _ _ (Prob.Always_mono _ _ _ (fun r hr => ?_) (run_beta _ _ _))]
          · norm_num
          · by_cases h2 : r.2 = m
            · rw [h2] at hr; simp [← hr, hm]
            · simp [h2]
        simp [prRun, h0]

    /-- Adding up over finitely many traces -/
    theorem sum_Pr {β M : Type} [DecidableEq M] (x : Prob.Rand β) (E : β → Bool) (g : β → M)
        (s : Finset M) : ∑ m ∈ s, Prob.Pr x (fun r => E r && decide (g r = m)) =
          Prob.Pr x (fun r => E r && decide (g r ∈ s)) := by
      induction x with
      | done r => cases hE : E r <;> simp [Prob.Pr, hE]
      | flip next ih => simp only [Prob.Pr, ← Finset.sum_div, Finset.sum_add_distrib, ih]

    /-- A random run has finitely many results -/
    theorem finite_results {β M : Type} [DecidableEq M] (x : Prob.Rand β) (g : β → M) :
        ∃ s : Finset M, Prob.Always x (fun r => g r ∈ s) := by
      induction x with
      | done r => exact ⟨{g r}, Finset.mem_singleton_self _⟩
      | flip next ih =>
        obtain ⟨s0, h0⟩ := ih false
        obtain ⟨s1, h1⟩ := ih true
        refine ⟨s0 ∪ s1, fun c => ?_⟩
        cases c
        · exact Prob.Always_mono _ _ _ (fun _ h => Finset.mem_union_left _ h) h0
        · exact Prob.Always_mono _ _ _ (fun _ h => Finset.mem_union_right _ h) h1

    /-- Axiom 2: the probability of the answer b is the sum over all the traces with answer b -/
    theorem exec_sum {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (p : Prot α n)
        (a z : Machine α n) (b : Bool) :
        HasSum (fun m => if beta m = some b then prExecT p a z m else 0) (prExec p a z b) := by
      have hf : (fun m => if beta m = some b then prExecT p a z m else 0) = fun m =>
          prRun (world p a z) startMessage
            (fun r => decide (r.1 = some b) && decide (r.2 = m)) :=
        funext fun m => (prRun_answer_trace _ _ b m).symm
      rw [hf]
      refine hasSum_of_isLUB_of_nonneg _ (fun m =>
        le_trans (by exact_mod_cast (Prob.Pr_range _ _).1) (le_prRun 0 _ _ _)) ⟨?_, ?_⟩
      · -- finitely many traces never add up to more than the probability of b
        rintro _ ⟨s, rfl⟩
        refine le_of_tendsto' (tendsto_finsetSum s fun m _ =>
          prRun_tendsto (world p a z) startMessage _ (by simp)) fun k => ?_
        refine le_trans ?_ (le_prRun k _ _ _)
        have h := sum_Pr (run k (world p a z) startMessage) (fun r => decide (r.1 = some b))
          Prod.snd s
        have h' := Prob.Pr_mono (run k (world p a z) startMessage)
          (fun r => decide (r.1 = some b) && decide (r.2 ∈ s)) (fun r => decide (r.1 = some b))
          (fun r hr => (Bool.and_eq_true _ _ ▸ hr).1)
        exact_mod_cast h.le.trans h'
      · -- for each k, finitely many traces are enough
        intro u hu
        refine ciSup_le fun k => ?_
        obtain ⟨s, hs⟩ := finite_results (run k (world p a z) startMessage) Prod.snd
        refine le_trans ?_ (hu ⟨s, rfl⟩)
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun m _ => le_prRun k _ _ _)
        have h := sum_Pr (run k (world p a z) startMessage) (fun r => decide (r.1 = some b))
          Prod.snd s
        have h' := Prob.Pr_congr (run k (world p a z) startMessage)
          (fun r => decide (r.1 = some b)) (fun r => decide (r.1 = some b) && decide (r.2 ∈ s))
          (Prob.Always_mono _ _ _ (fun r hr => by simp [show r.2 ∈ s from hr]) hs)
        exact_mod_cast h'.trans h.symm

    /-- "Non-probabilistic" in the paper: Z never flips a coin -/
    def deterministic {α : Type} {n : Nat} (z : Machine α n) : Prop :=
      ∃ (f : z.State → Message α n → (z.State × Option (Message α n))),
        ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m)

    /-- z(m) in the paper: replays the script `l`. If a message is not the expected one, it stops
    with the opposite answer -/
    def canonical {α : Type} [Inhabited α] [DecidableEq α] {n : Nat}
        (l : List (Message α n)) : Machine α n where
      State := List (Message α n)
      state := l
      step s msg := (
        let finalBit : Bool := !((beta l).getD true)
        let endMsg : Message α n := {
          src := .env
          dst := .env
          kind := .final finalBit
          payload := default
        }
        match s with
        | a :: b :: rest => if a == msg then pure (rest, some b) else pure ([], some endMsg)
        | _ => pure ([], some endMsg)
      )

    /-- The replaying Z never flips a coin -/
    theorem canonical_deterministic {α : Type} [Inhabited α] [DecidableEq α] {n : Nat}
        (l : List (Message α n)) : deterministic (canonical l) := by
      -- without coins, one run on any coins gives the only possible result
      refine ⟨fun s m => ((canonical l).step s m).sample (fun _ => false), fun s m => ?_⟩
      match s with
      | [] => rfl
      | [_] => rfl
      | a :: _ :: _ => simp only [canonical]; split <;> rfl

    /-! Axiom 3: the replaying Z is correct -/

    /-- "Z, starting in state s, gives exactly the answers written in the script" -/
    def follows {α : Type} {n : Nat} [Inhabited α] {S : Type}
        (f : S → Message α n → S × Option (Message α n)) : S → List (Message α n) → Prop
      | _, [] => True
      | _, [_] => False
      | s, i :: o :: rest =>
        outgoing .env (f s i).2 = o ∧ ((∃ b : Bool, o.kind = .final b) → rest = []) ∧
          follows f (f s i).1 rest

    /-- A round where Z runs, without coins -/
    theorem run_env_pure {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (hr : resolve w msg.dst = .env) (hs : E.step E.state msg = pure (s', out)) :
        run (k + 1) { w with env := E } msg = afterEnv k w E msg s' out := by
      rw [run_env k w E msg hr, hs, pure_bind]

    /-- `afterEnv` when Z gave its final bit -/
    theorem afterEnv_final {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (b : Bool) (hf : (outgoing .env out).kind = .final b) :
        afterEnv k w E msg s' out = pure (some b, [msg, outgoing .env out]) := by
      simp [afterEnv, hf]

    /-- `afterEnv` when Z goes on -/
    theorem afterEnv_go {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (hf : ¬ ∃ b : Bool, (outgoing .env out).kind = .final b) :
        afterEnv k w E msg s' out = (fun r => (r.1, msg :: outgoing .env out :: r.2)) <$>
          run k { w with env := { E with state := s' } } (outgoing .env out) := by
      unfold afterEnv
      split
      · rename_i b h; exact absurd ⟨b, h⟩ hf
      · rfl

    /-- The trace after Z ran always starts with the message Z received -/
    theorem afterEnv_head {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n)) :
        Prob.Always (afterEnv k w E msg s' out) (fun r => r.2.head? = some msg) := by
      by_cases hf : ∃ b : Bool, (outgoing .env out).kind = .final b
      · obtain ⟨b, hb⟩ := hf
        rw [afterEnv_final k w E msg s' out b hb]; rfl
      · rw [afterEnv_go k w E msg s' out hf]
        apply Prob.Always_map
        generalize run k { w with env := { E with state := s' } } (outgoing .env out) = x
        induction x with
        | done r => rfl
        | flip next ih => exact ih

    /-- Every trace of a coin-free Z is a script that Z follows -/
    theorem run_follows {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (f : z.State → Message α n → z.State × Option (Message α n))
        (hz : ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m)) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State),
          Prob.Always (run k { w with env := { z with state := s } } msg)
            (fun r => follows f s r.2) := by
      intro k
      induction k with
      | zero => intro w msg s; exact True.intro
      | succ k ih =>
        intro w msg s
        by_cases hr : resolve w msg.dst = .env
        · rw [run_env_pure k w { z with state := s } msg (f s msg).1 (f s msg).2 hr (hz s msg)]
          by_cases hf : ∃ b : Bool, (outgoing .env (f s msg).2).kind = .final b
          · obtain ⟨b, hb⟩ := hf
            rw [afterEnv_final _ _ _ _ _ _ b hb]
            exact ⟨rfl, fun _ => rfl, True.intro⟩
          · rw [afterEnv_go _ _ _ _ _ _ hf]
            apply Prob.Always_map
            exact Prob.Always_mono _ _ _ (fun r h => ⟨rfl, fun h' => absurd h' hf, h⟩) (ih _ _ _)
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h]
          exact Prob.Always_bind _ _ _ (fun r => ih _ _ _)

    /-- Z and the replaying Z, run side by side. `m` is the whole script, `l` what is left of it -/
    theorem lockstep {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (z : Machine α n)
        (f : z.State → Message α n → z.State × Option (Message α n))
        (hz : ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m))
        (m : List (Message α n)) (b : Bool) (hm : beta m = some b) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State)
          (l : List (Message α n)), follows f s l → beta l = some b →
          Prob.Pr (run k { w with env := { z with state := s } } msg) (fun r => r.2 = l) =
            Prob.Pr (run k { w with env := { canonical m with state := l } } msg)
              (fun r => r.2 = l) ∧
          Prob.Pr (run k { w with env := { canonical m with state := l } } msg)
              (fun r => r.2 = l) =
            Prob.Pr (run k { w with env := { canonical m with state := l } } msg)
              (fun r => r.1 = some b) := by
      intro k
      induction k with
      | zero =>
        intro w msg s l _ hb
        have hl : [] ≠ l := by intro h; subst h; simp [beta] at hb
        exact ⟨rfl, by simp [run, pure, Prob.Pr, hl]⟩
      | succ k ih =>
        intro w msg s l hl hb
        by_cases hr : resolve w msg.dst = .env
        · match l, hl, hb with
          | [], _, hb => simp [beta] at hb
          | i :: o :: rest, ⟨ho, hend, hrest⟩, hb =>
            rw [run_env_pure k w { z with state := s } msg (f s msg).1 (f s msg).2 hr (hz s msg)]
            by_cases hi : i = msg
            · -- Z receives what the script says: both give the same answer
              subst hi
              have hsrc : outgoing .env (some o) = o := by rw [← ho]; exact outgoing_outgoing _
              have hc : (canonical m).step (i :: o :: rest) i = pure (rest, some o) := by
                simp [canonical]
              rw [run_env_pure k w { canonical m with state := i :: o :: rest } i
                rest (some o) hr hc]
              by_cases hf : ∃ b' : Bool, o.kind = .final b'
              · obtain ⟨b', hb'⟩ := hf
                have hnil : rest = [] := hend ⟨b', hb'⟩
                subst hnil
                have hbb : b' = b := by simpa [beta, hb'] using hb
                subst hbb
                rw [afterEnv_final _ _ _ _ _ _ b' (by rw [ho]; exact hb'),
                  afterEnv_final k w { canonical m with state := i :: o :: [] } i
                    [] (some o) b' (by rw [hsrc]; exact hb'), ho, hsrc]
                simp [pure, Prob.Pr]
              · have hb2 : beta rest = some b := by
                  rw [← beta_zView .env i o rest (fun b' _ h => hf ⟨b', h⟩)]; exact hb
                rw [afterEnv_go _ _ _ _ _ _ (by rw [ho]; exact hf),
                  afterEnv_go k w { canonical m with state := i :: o :: rest } i
                    rest (some o) (by rw [hsrc]; exact hf), ho, hsrc]
                have := ih w o (f s i).1 rest hrest hb2
                simpa [Prob.Pr_map] using this
            · -- Z receives something else: the replaying Z stops with the opposite bit
              have hc : (canonical m).step (i :: o :: rest) msg = pure ([], some
                  { src := .env, dst := .env, kind := .final (!b), payload := default }) := by
                simp [canonical, hi, hm]
              have hne : msg ≠ i := fun h => hi h.symm
              rw [run_env_pure k w { canonical m with state := i :: o :: rest } msg
                [] _ hr hc, afterEnv_final k w { canonical m with state := i :: o :: rest } msg
                [] (some _) (!b) rfl]
              constructor
              · rw [Prob.Pr_zero _ _ (Prob.Always_mono _ _ _ (fun r h => by
                  apply decide_eq_false
                  intro h'
                  rw [h'] at h
                  exact hi (Option.some.inj h)) (afterEnv_head _ _ _ _ _ _))]
                simp [pure, Prob.Pr, hne]
              · cases b <;> simp [pure, Prob.Pr, hne]
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h, h]
          exact ⟨Prob.Pr_bind_congr _ _ _ _ _ (fun r => (ih _ _ _ _ hl hb).1),
            Prob.Pr_bind_congr _ _ _ _ _ (fun r => (ih _ _ s _ hl hb).2)⟩

    /-- Axiom 3 -/
    theorem canonical_correct {α : Type} {n : Nat} [Inhabited α] [DecidableEq α]
        (z : Machine α n) (m : List (Message α n)) (b : Bool) (hz : deterministic z)
        (hm : ∃ (p : Prot α n) (a : Machine α n), 0 < prExecT p a z m)
        (hb : beta m = some b) (p : Prot α n) (a : Machine α n) :
        prExecT p a z m = prExecT p a (canonical m) m ∧
          prExecT p a (canonical m) m = prExec p a (canonical m) b := by
      obtain ⟨f, hf⟩ := hz
      have hfol : follows f z.state m := by
        obtain ⟨p', a', h⟩ := hm
        obtain ⟨k, hk⟩ := exists_run_pos _ _ _ h
        by_contra hno                          -- if Z does not follow m, then m never happens
        have h0 : Prob.Pr (run k (world p' a' z) startMessage)
            (fun r => r.1.isSome && decide (r.2 = m)) = 0 := by
          refine Prob.Pr_zero _ _ (Prob.Always_mono _ _ _ (fun r hr => ?_)
            (run_follows z f hf k (world p' a' z) startMessage z.state))
          have h2 : r.2 ≠ m := fun h2 => hno (h2 ▸ hr)
          simp [h2]
        rw [h0] at hk
        exact absurd hk (by decide)
      -- m contains an answer, so a run with trace m is always finished
      have hdone : ∀ (k : Nat) (w : World α n), Prob.Pr (run k w startMessage)
          (fun r => r.1.isSome && decide (r.2 = m)) =
            Prob.Pr (run k w startMessage) (fun r => decide (r.2 = m)) := fun k w =>
        Prob.Pr_congr _ _ _ (Prob.Always_mono _ _ _ (fun r hr => by
          by_cases h2 : r.2 = m
          · rw [h2, hb] at hr; simp [← hr]
          · simp [h2]) (run_beta _ _ _))
      have key := fun k => lockstep z f hf m b hb k (world p a z) startMessage z.state m hfol hb
      exact ⟨prRun_congr fun k => (hdone _ _).trans ((key k).1.trans (hdone _ _).symm),
        prRun_congr fun k => (hdone _ _).trans (key k).2⟩

    /-! Axiom 4: coins do not help Z

      Idea: write a list of coin results inside Z, and let Z read them instead of flipping.
        1. `halfFrozen`: reads the list, and flips real coins when the list is over
        2. Z with an empty list is Z itself
        3. Z with list l is the average of Z with l ++ [false] and Z with l ++ [true]
        4. `stopped`: never flips. When the list is over, it is silent forever, so it answers at
           most as often as `halfFrozen`. With a long enough list, k messages never use it up
      If no `stopped` Z sees a difference, by 4 and 3 neither does Z with an empty list.
    -/

    /-- Run x with the coins in the list, then with real ones. Also gives the unused coins -/
    def feed {β : Type} : Prob.Rand β → List Bool → Prob.Rand (β × List Bool)
      | .done b, l => .done (b, l)
      | .flip next, [] => .flip (fun c => feed (next c) [])
      | .flip next, c :: l => feed (next c) l

    /-- Run x with the coins in the list. `none`: the list was too short -/
    def feedAll {β : Type} : Prob.Rand β → List Bool → Option (β × List Bool)
      | .done b, l => some (b, l)
      | .flip _, [] => none
      | .flip next, c :: l => feedAll (next c) l

    /-- Z reads its coins from the list, then flips real ones -/
    def halfFrozen {α : Type} {n : Nat} (z : Machine α n) (l : List Bool) : Machine α n where
      State := z.State × List Bool
      state := (z.state, l)
      step s msg := do
        let ((s', out), l') ← feed (z.step s.1 msg) s.2
        pure ((s', l'), out)

    /-- One step of a Z that reads its coins from a list. `none`: it is silent forever -/
    def stopStep {α : Type} {n : Nat} (z : Machine α n) (msg : Message α n) :
        Option (z.State × List Bool) → Option (z.State × List Bool) × Option (Message α n)
      | none => (none, none)
      | some (s, l) => match feedAll (z.step s msg) l with
        | none => (none, none)
        | some r => (some (r.1.1, r.2), r.1.2)

    /-- Z reads its coins from the list. When the list is over, it is silent forever -/
    def stopped {α : Type} {n : Nat} (z : Machine α n)
        (st : Option (z.State × List Bool)) : Machine α n where
      State := Option (z.State × List Bool)
      state := st
      step s msg := pure (stopStep z msg s)

    /-- `afterEnv` only depends on how `run` goes on -/
    theorem afterEnv_congr {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E E' : Machine α n) (msg : Message α n) (s : E.State) (s' : E'.State)
        (out : Option (Message α n)) (G : Option Bool → Bool)
        (h : Prob.Pr (run k { w with env := { E with state := s } } (outgoing .env out))
            (fun r => G r.1) =
          Prob.Pr (run k { w with env := { E' with state := s' } } (outgoing .env out))
            (fun r => G r.1)) :
        Prob.Pr (afterEnv k w E msg s out) (fun r => G r.1) =
          Prob.Pr (afterEnv k w E' msg s' out) (fun r => G r.1) := by
      unfold afterEnv
      split
      · rfl
      · rw [Prob.Pr_map, Prob.Pr_map]; exact h

    /-- Step 2: with an empty list, nothing changes -/
    theorem half_nil {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (G : Option Bool → Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State),
          Prob.Pr (run k { w with env := { z with state := s } } msg) (fun r => G r.1) =
            Prob.Pr (run k { w with env := halfFrozen { z with state := s } [] } msg)
              (fun r => G r.1) := by
      intro k
      induction k with
      | zero => intro w msg s; rfl
      | succ k ih =>
        intro w msg s
        by_cases hr : resolve w msg.dst = .env
        · rw [run_env k w _ msg hr, run_env k w _ msg hr]
          simp only [halfFrozen, bind_assoc, pure_bind]
          generalize z.step s msg = x
          induction x with
          | done r => exact afterEnv_congr _ _ _ _ _ _ _ _ _ (ih _ _ _)
          | flip next ihx =>
            show (_ + _) / 2 = (_ + _) / 2
            exact congrArg (· / 2) (congr (congrArg _ (ihx false)) (ihx true))
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h, h]
          exact Prob.Pr_bind_congr _ _ _ _ _ (fun r => ih _ _ _)

    /-- Step 3: one more coin in the list is an average over that coin -/
    theorem half_avg {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (G : Option Bool → Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State) (l : List Bool),
          Prob.Pr (run k { w with env := halfFrozen { z with state := s } l } msg)
              (fun r => G r.1) =
            (Prob.Pr (run k { w with env := halfFrozen { z with state := s } (l ++ [false]) } msg)
                (fun r => G r.1) +
              Prob.Pr (run k { w with env := halfFrozen { z with state := s } (l ++ [true]) } msg)
                (fun r => G r.1)) / 2 := by
      intro k
      induction k with
      | zero => intro w msg s l; simp only [run]; grind
      | succ k ih =>
        intro w msg s l
        by_cases hr : resolve w msg.dst = .env
        · rw [run_env k w _ msg hr, run_env k w _ msg hr, run_env k w _ msg hr]
          simp only [halfFrozen, bind_assoc, pure_bind]
          generalize z.step s msg = x
          induction x generalizing l with
          | done r =>
            show Prob.Pr (afterEnv _ _ _ _ _ _) _ =
              (Prob.Pr (afterEnv _ _ _ _ _ _) _ + Prob.Pr (afterEnv _ _ _ _ _ _) _) / 2
            unfold afterEnv
            simp only
            split
            · grind
            · simp only [Prob.Pr_map]; exact ih w (outgoing .env r.2) r.1 l
          | flip next ihx =>
            cases l with
            | nil => rfl          -- the new coin is exactly the one flipped here
            | cons c l => exact ihx c l
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h, h, h]
          exact Prob.Pr_bind_avg _ _ _ _ _ (fun r => ih _ _ _ _)

    /-- A property that starts to hold from some length on, for each result of x,
    has one length that works for all results. Possible because x is a finite tree -/
    theorem common_bound {β γ : Type} (x : Prob.Rand β) (f g : List Bool → β → Prob.Rand γ)
        (E : γ → Bool)
        (h : ∀ b : β, ∃ N : Nat, ∀ l : List Bool, N ≤ l.length →
          Prob.Pr (f l b) E = Prob.Pr (g l b) E) :
        ∃ N : Nat, ∀ l : List Bool, N ≤ l.length →
          Prob.Pr (x >>= f l) E = Prob.Pr (x >>= g l) E := by
      induction x with
      | done b => exact h b
      | flip next ih =>
        obtain ⟨N0, h0⟩ := ih false
        obtain ⟨N1, h1⟩ := ih true
        refine ⟨max N0 N1, fun l hl => ?_⟩
        show (_ + _) / 2 = (_ + _) / 2
        exact congrArg (· / 2) (congr (congrArg _ (h0 l (by omega))) (h1 l (by omega)))

    /-- A round where `stopped` runs -/
    theorem run_stopped {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (st : Option (z.State × List Bool)) (k : Nat) (w : World α n)
        (msg : Message α n) (hr : resolve w msg.dst = .env) :
        run (k + 1) { w with env := stopped z st } msg =
          afterEnv k w (stopped z none) msg (stopStep z msg st).1 (stopStep z msg st).2 :=
      run_env_pure k w (stopped z st) msg _ _ hr rfl

    /-- A round where `halfFrozen` runs -/
    theorem run_half {α : Type} {n : Nat} [Inhabited α] (z : Machine α n) (s : z.State)
        (l : List Bool) (k : Nat) (w : World α n) (msg : Message α n)
        (hr : resolve w msg.dst = .env) :
        run (k + 1) { w with env := halfFrozen { z with state := s } l } msg =
          feed (z.step s msg) l >>= fun r =>
            afterEnv k w (halfFrozen z []) msg (r.1.1, r.2) r.1.2 := by
      rw [run_env k w _ msg hr]
      simp only [halfFrozen, bind_assoc, pure_bind]
      rfl

    /-- `afterEnv` can only grow if the rest of the run grows -/
    theorem afterEnv_le {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E E' : Machine α n) (msg : Message α n) (s : E.State) (s' : E'.State)
        (out : Option (Message α n)) (b : Bool)
        (h : Prob.Pr (run k { w with env := { E with state := s } } (outgoing .env out))
            (fun r => r.1 = some b) ≤
          Prob.Pr (run k { w with env := { E' with state := s' } } (outgoing .env out))
            (fun r => r.1 = some b)) :
        Prob.Pr (afterEnv k w E msg s out) (fun r => r.1 = some b) ≤
          Prob.Pr (afterEnv k w E' msg s' out) (fun r => r.1 = some b) := by
      unfold afterEnv
      split
      · exact Rat.le_refl
      · rw [Prob.Pr_map, Prob.Pr_map]; exact h

    /-- A Z that is silent forever never answers -/
    theorem stopped_none {α : Type} {n : Nat} [Inhabited α] (z : Machine α n) (b : Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n),
          Prob.Pr (run k { w with env := stopped z none } msg) (fun r => r.1 = some b) = 0 := by
      intro k
      induction k with
      | zero => intro w msg; simp [run, pure, Prob.Pr]
      | succ k ih =>
        intro w msg
        by_cases hr : resolve w msg.dst = .env
        · rw [run_stopped z none k w msg hr]
          show Prob.Pr ((fun r => (r.1, msg :: outgoing .env none :: r.2)) <$>
            run k { w with env := stopped z none } (outgoing .env none)) _ = 0
          rw [Prob.Pr_map]
          exact ih _ _
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h, Prob.Pr_bind_congr x _ (fun _ => pure ()) _ (fun _ => false)
            (fun r => by rw [ih]; rfl), Prob.Pr_const]
          rfl

    /-- A coin-free Z that stops early answers at most as often as Z -/
    theorem stopped_le {α : Type} {n : Nat} [Inhabited α] (z : Machine α n) (b : Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State) (l : List Bool),
          Prob.Pr (run k { w with env := stopped z (some (s, l)) } msg) (fun r => r.1 = some b) ≤
            Prob.Pr (run k { w with env := halfFrozen { z with state := s } l } msg)
              (fun r => r.1 = some b) := by
      intro k
      induction k with
      | zero => intro w msg s l; exact Rat.le_refl
      | succ k ih =>
        intro w msg s l
        by_cases hr : resolve w msg.dst = .env
        · rw [run_stopped z _ k w msg hr, run_half z s l k w msg hr]
          simp only [stopStep]
          generalize z.step s msg = x
          induction x generalizing l with
          | done r => exact afterEnv_le k w _ (halfFrozen z []) msg _ _ r.2 b (ih _ _ r.1 l)
          | flip next ihx =>
            cases l with
            | nil =>
              refine le_trans (le_of_eq ?_) (Prob.Pr_range _ _).1
              show Prob.Pr ((fun r => (r.1, msg :: outgoing .env none :: r.2)) <$>
                run k { w with env := stopped z none } (outgoing .env none)) _ = 0
              rw [Prob.Pr_map]
              exact stopped_none z b k _ _
            | cons c l => exact ihx c l
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          rw [h, h]
          exact Prob.Pr_bind_le _ _ _ _ _ fun r => ih _ _ _ _

    /-- With a long enough list, k steps never use it up -/
    theorem half_stopped {α : Type} {n : Nat} [Inhabited α] (z : Machine α n) (b : Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State),
          ∃ N : Nat, ∀ l : List Bool, N ≤ l.length →
            Prob.Pr (run k { w with env := halfFrozen { z with state := s } l } msg)
                (fun r => r.1 = some b) =
              Prob.Pr (run k { w with env := stopped z (some (s, l)) } msg)
                (fun r => r.1 = some b) := by
      intro k
      induction k with
      | zero => intro w msg s; exact ⟨0, fun _ _ => rfl⟩
      | succ k ih =>
        intro w msg s
        by_cases hr : resolve w msg.dst = .env
        · simp only [run_stopped z _ k w msg hr, run_half z s _ k w msg hr, stopStep]
          generalize z.step s msg = x
          induction x with
          | done r =>
            obtain ⟨N, hN⟩ := ih w (outgoing .env r.2) r.1
            exact ⟨N, fun l hl => afterEnv_congr k w (halfFrozen z []) (stopped z none) msg
              (r.1, l) (some (r.1, l)) r.2 (fun o => o = some b) (hN l hl)⟩
          | flip next ihx =>
            obtain ⟨N0, h0⟩ := ihx false
            obtain ⟨N1, h1⟩ := ihx true
            refine ⟨max N0 N1 + 1, fun l hl => ?_⟩
            match l, hl with
            | false :: l, hl => exact h0 l (by simp at hl; omega)
            | true :: l, hl => exact h1 l (by simp at hl; omega)
        · obtain ⟨β, x, w', next, h⟩ := run_other w msg hr
          simp only [h]
          exact common_bound x
            (fun l r => run k { w' r with env := halfFrozen { z with state := s } l } (next r))
            (fun l r => run k { w' r with env := stopped z (some (s, l)) } (next r)) _
            fun r => ih _ _ _

    /-- If no coin-free Z answers b more often in w than in w', neither does Z -/
    theorem coins_le {α : Type} {n : Nat} [Inhabited α] (z : Machine α n) (b : Bool)
        (w w' : World α n) (msg : Message α n)
        (h : ∀ l : List Bool,
          prRun { w with env := stopped z (some (z.state, l)) } msg (fun r => r.1 = some b) ≤
          prRun { w' with env := stopped z (some (z.state, l)) } msg (fun r => r.1 = some b)) :
        prRun { w with env := z } msg (fun r => r.1 = some b) ≤
          prRun { w' with env := z } msg (fun r => r.1 = some b) := by
      have hnil : ∀ (v : World α n) (k : Nat), Prob.Pr (run k { v with env := z } msg)
          (fun r => r.1 = some b) = Prob.Pr (run k { v with env := halfFrozen z [] } msg)
            (fun r => r.1 = some b) := fun v k => half_nil z (fun o => o = some b) k v msg z.state
      refine ciSup_le fun k => ?_
      obtain ⟨N, hN⟩ := half_stopped z b k w msg z.state
      -- go back from long lists to the empty one, one coin at a time
      have back : ∀ (d : Nat) (l : List Bool), N ≤ l.length + d →
          (Prob.Pr (run k { w with env := halfFrozen z l } msg) (fun r => r.1 = some b) : ℝ) ≤
            prRun { w' with env := halfFrozen z l } msg (fun r => r.1 = some b) := by
        intro d
        induction d with
        | zero =>
          intro l hl
          calc (Prob.Pr (run k { w with env := halfFrozen z l } msg) (fun r => r.1 = some b) : ℝ)
              = Prob.Pr (run k { w with env := stopped z (some (z.state, l)) } msg)
                  (fun r => r.1 = some b) := by
                exact_mod_cast hN l (by omega)
            _ ≤ _ := le_prRun k _ _ _
            _ ≤ _ := h l
            _ ≤ _ := ciSup_mono (run_bdd _ _ _) fun j => by
                exact_mod_cast stopped_le z b j w' msg z.state l
        | succ d ih =>
          intro l hl
          have i0 := ih (l ++ [false]) (by simp; omega)
          have i1 := ih (l ++ [true]) (by simp; omega)
          have e : (Prob.Pr (run k { w with env := halfFrozen z l } msg)
              (fun r => r.1 = some b) : ℝ) = _ := congrArg (fun q : Rat => (q : ℝ))
                (half_avg z (fun o => o = some b) k w msg z.state l)
          have T := fun l' => prRun_tendsto { w' with env := halfFrozen z l' } msg
            (fun r => r.1 = some b) (by simp)
          have e' : prRun { w' with env := halfFrozen z l } msg (fun r => r.1 = some b) =
              (prRun { w' with env := halfFrozen z (l ++ [false]) } msg (fun r => r.1 = some b) +
                prRun { w' with env := halfFrozen z (l ++ [true]) } msg
                  (fun r => r.1 = some b)) / 2 := by
            refine tendsto_nhds_unique (T l) ((((T _).add (T _)).div_const 2).congr fun j => ?_)
            exact_mod_cast (half_avg z (fun o => o = some b) j w' msg z.state l).symm
          rw [e, e']
          push_cast
          exact div_le_div_of_nonneg_right (add_le_add i0 i1) (by norm_num)
      have := back N [] (by simp)
      rw [hnil w k]
      refine this.trans (le_of_eq ?_)
      exact iSup_congr fun j => by exact_mod_cast (hnil w' j).symm

    /-- Axiom 4. The coin-free Z sees the difference on the same answer b as Z -/
    theorem deterministic_complete {α : Type} {n : Nat} [Inhabited α]
        (A : Machine α n) (π : Prot α n) (S : Machine α n) (F : Prot α n)
        (h : ∃ (Z : Machine α n) (b : Bool), prExec π A Z b ≠ prExec F S Z b) :
        ∃ Zₙ : Machine α n, deterministic Zₙ ∧ ∃ b : Bool, prExec π A Zₙ b ≠ prExec F S Zₙ b := by
      obtain ⟨Z, b, hZ⟩ := h
      by_contra hno                -- suppose no coin-free Z sees a difference
      have hs : ∀ l : List Bool, prExec π A (stopped Z (some (Z.state, l))) b =
          prExec F S (stopped Z (some (Z.state, l))) b := fun l =>
        by_contra fun hne => hno ⟨_, ⟨_, fun _ _ => rfl⟩, b, hne⟩
      -- then Z does not see one either
      exact hZ (le_antisymm
        (coins_le Z b (world π A Z) (world F S Z) startMessage fun l => (hs l).le)
        (coins_le Z b (world F S Z) (world π A Z) startMessage fun l => (hs l).ge))

    /-- Our machines satisfy axioms 2-4 -/
    @[instance_reducible]
    noncomputable def createUCAxioms (α : Type) (n : Nat) [Inhabited α] [DecidableEq α] :
        UC.Abstract.UCAxioms where
      toUCSemantics := createUCSemantics α n
      β := beta
      canonical := canonical
      deterministic := deterministic
      prExecT_nonneg := prExecT_nonneg
      trace_finished := trace_finished
      canonical_deterministic := canonical_deterministic
      ax2 := exec_sum
      ax3 := canonical_correct
      ax4 := deterministic_complete

  end Impl

end UC
