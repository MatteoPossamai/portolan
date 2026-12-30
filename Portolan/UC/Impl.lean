import Portolan.UC.Abstract
import Portolan.Prob.Coin

set_option autoImplicit false

namespace UC

  namespace Impl

    -- Representation/Pointer to a given machine in the World
    inductive Endpoint (n : Nat) where
      | party (i: Fin n)
      | func
      | adv
      | env
      deriving Repr, DecidableEq

    inductive MsgKind where
      | initial
      | normal
      | wake
      | final (b : Bool)     -- the bit exists only when final
      deriving Repr, DecidableEq

    structure Message (α : Type) (n: Nat) where
      src: Endpoint n
      dst: Endpoint n
      kind: MsgKind
      payload: α
      deriving Repr, DecidableEq

    -- Party in the simulation. Can be:
    -- F, π , S, A, Z, and any party involved
    -- Machine as of ITM
    structure Machine (α : Type) (n: Nat) where
      State : Type
      state : State

      -- Rand is necessary since a step can flip coins (see Prob/Coin.lean)
      step  : State -> Message α n -> Prob.Rand (State × Option (Message α n))

    structure World (α : Type) (n: Nat) where
      parties: Fin n -> Machine α n
      func: Machine α n
      adv: Machine α n
      env: Machine α n
      corrupted_set: Fin n -> Bool

    structure Prot(α : Type) (n: Nat) where
      parties: Fin n -> Machine α n
      func: Machine α n

    def resolve {α : Type} {n : Nat} (w : World α n) (dst: Endpoint n) : Endpoint n :=
      -- If corrupted goes to adversary
      match dst with
        | .party idx => if w.corrupted_set idx then Endpoint.adv else Endpoint.party idx
        | other => other

    def get {α : Type} {n : Nat} (w : World α n) (dst: Endpoint n) : Machine α n :=
      match dst with
        | .party idx => w.parties idx
        | .adv => w.adv
        | .env => w.env
        | .func => w.func

    def set {α : Type} {n : Nat} (w: World α n) (endp: Endpoint n) (m : Machine α n): World α n :=
      match endp with
        | .party idx => {w with parties := fun j => if j = idx then m else w.parties j}
        | .adv => {w with adv := m}
        | .env => {w with env := m}
        | .func => {w with func := m}

    def zView {α : Type} {n : Nat} (e : Endpoint n)
        (inp out : Message α n) : List (Message α n) :=
      match e with
        | .env => List.cons inp [out]
        | _  => []

    def run {α : Type} {n : Nat} [Inhabited α] :
        Nat → World α n → Message α n → Prob.Rand (Option Bool × List (Message α n))
      | 0, _, _ => do                                   -- out of fuel
          pure (none, [])
      | k + 1, w, msg => do                             -- deliver msg
          let e : Endpoint n := resolve w msg.dst
          let m : Machine α n := get w e
          let (s', out) ← m.step m.state msg            -- run the machine
          let w' : World α n := set w e { m with state := s' }
          match out with
          | none =>
            -- Does nothing -> Control goes back to the environment
            let wake : Message α n := { src := e, dst := .env, kind := .wake, payload := default }
            let (b, rest) ← run k w' wake
            pure (b, zView e msg wake ++ rest)
          | some next =>
            match e, next.kind with
              | .env, .final b => pure (b, [msg, next])
              | _, _ =>
                  let (b, rest) ← run k w' next
                  pure (b, zView e msg next ++ rest)

    -- Constant
    def MAX_ITER: Nat := 1000000
    def START_MESSAGE {α : Type} {n : Nat} [Inhabited α]: Message α n := {
          src := .env,
          dst := .env,
          kind := .initial,
          payload := default
        }

    -- TODO: review
    -- for now none is corrupt, attacker just passive.
    def corrupted_set {n: Nat}: Fin n -> Bool := fun _ => false

    -- The world at the start of a run
    def world {α : Type} {n : Nat} (prot: Prot α n) (adv: Machine α n) (env: Machine α n) :
        World α n := {
          parties := prot.parties,
          func := prot.func,
          adv := adv,
          env := env,
          corrupted_set := corrupted_set }

    -- `<$>` changes the result of a random run: here it keeps one half of the pair
    def exec {α : Type} {n : Nat} [Inhabited α] (prot: Prot α n) (adv: Machine α n)
        (env: Machine α n) : Prob.Rand (Option Bool) :=
      Prod.fst <$> run MAX_ITER (world prot adv env) START_MESSAGE

    def execT {α : Type} {n : Nat} [Inhabited α] (prot: Prot α n) (adv: Machine α n)
        (env: Machine α n) : Prob.Rand (List (Message α n)) :=
      Prod.snd <$> run MAX_ITER (world prot adv env) START_MESSAGE

    @[instance_reducible]
    def createUcSemantic (α : Type) (n : Nat) [Inhabited α] : UC.Abstract.UCSemantics where
      Prot  := Prot α n
      Adv   := Machine α n
      Env   := Machine α n
      Msg   := Message α n
      exec  := exec
      execT := execT

    def beta {α : Type} {n : Nat} (list : List (Message α n)) : Option Bool :=
            match list.getLast? with
              | none => none
              | some message =>
                match message.kind with
                  | .final b => b
                  | _ => none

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

    -- What Z effectively says: staying silent counts as a wake message to itself
    def said {α : Type} {n : Nat} [Inhabited α] (out : Option (Message α n)) : Message α n :=
      out.getD { src := .env, dst := .env, kind := .wake, payload := default }

    -- What happens after Z took its step: s' is its new state, out what it sent
    def afterEnv {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n) (E : Machine α n)
        (msg : Message α n) (s' : E.State) (out : Option (Message α n)) :
        Prob.Rand (Option Bool × List (Message α n)) :=
      match (said out).kind with
      | .final b => pure (some b, [msg, said out])
      | _ => (fun r => (r.1, msg :: said out :: r.2)) <$>
          run k { w with env := { E with state := s' } } (said out)

    -- A round where Z runs: Z takes its step, then `afterEnv`
    theorem run_env {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (hr : resolve w msg.dst = .env) :
        run (k + 1) { w with env := E } msg =
          E.step E.state msg >>= fun r => afterEnv k w E msg r.1 r.2 := by
      have hr' : resolve { w with env := E } msg.dst = .env := hr
      simp only [run]
      rw [hr']
      refine congrArg (E.step E.state msg >>= ·) (funext fun r => ?_)
      obtain ⟨s', out⟩ := r
      cases out with
      | none => rfl
      | some next =>
        simp only [afterEnv, said, Option.getD]
        cases next.kind <;> rfl

    -- A round where Z does not run: same thing happens for every environment E.
    -- x is what the round gives: the new world, and the next message
    theorem run_other {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (msg : Message α n) (hr : resolve w msg.dst ≠ .env) :
        ∃ (β : Type) (x : Prob.Rand β) (w' : β → World α n) (next : β → Message α n),
          ∀ E : Machine α n, run (k + 1) { w with env := E } msg =
            x >>= fun r => run k { w' r with env := E } (next r) := by
      generalize he : resolve w msg.dst = e at hr
      refine ⟨_, (get w e).step (get w e).state msg,
        fun r => set w e { get w e with state := r.1 },
        fun r => r.2.getD { src := e, dst := .env, kind := .wake, payload := default },
        fun E => ?_⟩
      have he' : resolve { w with env := E } msg.dst = e := he
      simp only [run]
      rw [he']
      cases e with
      | env => exact absurd rfl hr
      | _ =>
        refine congrArg (_ >>= ·) (funext fun r => ?_)
        obtain ⟨s', out⟩ := r
        cases out with
        | none => exact bind_pure _
        | some next => exact bind_pure _

    -- `run` gives a bit and a trace: the bit is always the one at the end of the trace
    theorem run_beta {α : Type} {n : Nat} [Inhabited α] :
        ∀ (k : Nat) (w : World α n) (msg : Message α n),
          (fun r => beta r.2) <$> run k w msg = Prod.fst <$> run k w msg := by
      intro k
      induction k with
      | zero => intro w msg; rfl
      | succ k ih =>
        intro w msg
        by_cases hr : resolve w msg.dst = .env
        · rw [show run (k + 1) w msg = _ from run_env k w w.env msg hr, map_bind, map_bind]
          refine congrArg (_ >>= ·) (funext fun r => ?_)
          unfold afterEnv
          split
          · rename_i b hb                    -- Z gave its final bit
            simp [beta, hb]
          · rename_i hf                      -- Z goes on
            have h := ih { w with env := { w.env with state := r.1 } } (said r.2)
            simp only [Functor.map_map]
            rw [← h]
            exact congrArg (· <$> _) (funext fun q =>
              beta_zView .env msg (said r.2) q.2 (fun b _ => hf b))
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          rw [show run (k + 1) w msg = _ from h w.env, map_bind, map_bind]
          exact congrArg (_ >>= ·) (funext fun r => ih _ _)

    -- This is `ax2`
    theorem exec_beta {α : Type} {n : Nat} [Inhabited α] (p : Prot α n) (a z : Machine α n) :
        beta <$> execT p a z = exec p a z := by
      unfold execT exec
      rw [Functor.map_map]
      exact run_beta _ _ _

    def deterministic {α : Type} {n : Nat} (z : Machine α n) : Prop :=
      ∃ (f : z.State → Message α n → (z.State × Option (Message α n))),
        ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m)

    def canonical {α : Type} [Inhabited α] [DecidableEq α] {n : Nat} (l : List (Message α n)) : Machine α n where
      State := List (Message α n)
      state := l
      step s msg := (
        let final_b: Bool := !((beta l).getD true)
        let end_msg: Message α n := {
          src := .env
          dst := .env
          kind := .final final_b
          payload := default
        }
        match s with
        | a :: b :: rest => if a == msg then pure (rest, some b) else pure ([], some end_msg)
        | _ => pure ([], some end_msg)
      )

    /-! Axiom 3: the replaying Z is correct -/

    -- "Z, starting in state s, gives exactly the answers written in the script"
    def follows {α : Type} {n : Nat} [Inhabited α] {S : Type}
        (f : S → Message α n → S × Option (Message α n)) : S → List (Message α n) → Prop
      | _, [] => True
      | _, [_] => False
      | s, i :: o :: rest =>
        said (f s i).2 = o ∧ ((∃ b : Bool, o.kind = .final b) → rest = []) ∧
          follows f (f s i).1 rest

    -- A round where Z runs, without coins
    theorem run_env_pure {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (hr : resolve w msg.dst = .env) (hs : E.step E.state msg = pure (s', out)) :
        run (k + 1) { w with env := E } msg = afterEnv k w E msg s' out := by
      rw [run_env k w E msg hr, hs, pure_bind]

    -- `afterEnv` when Z gave its final bit
    theorem afterEnv_final {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (b : Bool) (hf : (said out).kind = .final b) :
        afterEnv k w E msg s' out = pure (some b, [msg, said out]) := by
      simp [afterEnv, hf]

    -- `afterEnv` when Z goes on
    theorem afterEnv_go {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n))
        (hf : ¬ ∃ b : Bool, (said out).kind = .final b) :
        afterEnv k w E msg s' out = (fun r => (r.1, msg :: said out :: r.2)) <$>
          run k { w with env := { E with state := s' } } (said out) := by
      unfold afterEnv
      split
      · rename_i b h; exact absurd ⟨b, h⟩ hf
      · rfl

    -- The trace after Z ran always starts with the message Z received
    theorem afterEnv_head {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (s' : E.State) (out : Option (Message α n)) :
        Prob.Always (afterEnv k w E msg s' out) (fun r => r.2.head? = some msg) := by
      by_cases hf : ∃ b : Bool, (said out).kind = .final b
      · obtain ⟨b, hb⟩ := hf
        rw [afterEnv_final k w E msg s' out b hb]; rfl
      · rw [afterEnv_go k w E msg s' out hf]
        apply Prob.Always_map
        generalize run k { w with env := { E with state := s' } } (said out) = x
        induction x with
        | done r => rfl
        | flip next ih => exact ih

    -- Every trace of a coin-free Z is a script that Z follows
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
          by_cases hf : ∃ b : Bool, (said (f s msg).2).kind = .final b
          · obtain ⟨b, hb⟩ := hf
            rw [afterEnv_final _ _ _ _ _ _ b hb]
            exact ⟨rfl, fun _ => rfl, True.intro⟩
          · rw [afterEnv_go _ _ _ _ _ _ hf]
            apply Prob.Always_map
            exact Prob.Always_mono _ _ _ (fun r h => ⟨rfl, fun h' => absurd h' hf, h⟩) (ih _ _ _)
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          rw [h]
          exact Prob.Always_bind _ _ _ (fun r => ih _ _ _)

    -- Z and the replaying Z, run side by side. `m` is the whole script, `l` what is left of it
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
                    [] (some o) b' hb', ho]
                simp [said, pure, Prob.Pr]
              · have hb2 : beta rest = some b := by
                  rw [← beta_zView .env i o rest (fun b' _ h => hf ⟨b', h⟩)]; exact hb
                rw [afterEnv_go _ _ _ _ _ _ (by rw [ho]; exact hf),
                  afterEnv_go k w { canonical m with state := i :: o :: rest } i
                    rest (some o) hf, ho]
                have := ih w o (f s i).1 rest hrest hb2
                simpa [said, Prob.Pr_map] using this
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
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          rw [h, h]
          exact ⟨Prob.Pr_bind_congr _ _ _ _ _ (fun r => (ih _ _ _ _ hl hb).1),
            Prob.Pr_bind_congr _ _ _ _ _ (fun r => (ih _ _ s _ hl hb).2)⟩

    -- This is `ax3`
    theorem canonical_correct {α : Type} {n : Nat} [Inhabited α] [DecidableEq α]
        (z : Machine α n) (m : List (Message α n)) (hz : deterministic z)
        (hm : ∃ (p : Prot α n) (a : Machine α n), 0 < Prob.Pr (execT p a z) (fun l => l = m))
        (hdone : beta m ≠ none) (p : Prot α n) (a : Machine α n) :
        Prob.Pr (execT p a z) (fun l => l = m) =
            Prob.Pr (execT p a (canonical m)) (fun l => l = m) ∧
          Prob.Pr (execT p a (canonical m)) (fun l => l = m) =
            Prob.Pr (exec p a (canonical m)) (fun b => b = beta m) := by
      obtain ⟨f, hf⟩ := hz
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hdone
      have hfol : follows f z.state m := by
        obtain ⟨p', a', h⟩ := hm
        apply Classical.byContradiction
        intro hno                              -- if Z does not follow m, then m never happens
        have h0 : Prob.Pr (execT p' a' z) (fun l => l = m) = 0 := by
          apply Prob.Pr_zero
          apply Prob.Always_map
          exact Prob.Always_mono _ _ _
            (fun r hr => decide_eq_false (fun h' => hno (h' ▸ hr)))
            (run_follows z f hf MAX_ITER (world p' a' z) START_MESSAGE z.state)
        rw [h0] at h
        exact absurd h (by decide)
      have key := lockstep z f hf m b hb MAX_ITER (world p a z) START_MESSAGE z.state m hfol hb
      unfold execT exec
      rw [hb]
      simp only [Prob.Pr_map]
      exact key

    /-! Axiom 4: coins do not help Z

      Idea: write a list of coin results inside Z, and let Z read them instead of flipping.
        1. `halfFrozen`: reads the list, and flips real coins when the list is over
        2. Z with an empty list is Z itself
        3. Z with list l is the average of Z with l ++ [false] and Z with l ++ [true]
        4. `frozen`: never flips. With a long enough list it is the same as `halfFrozen`
      If every frozen Z sees no difference, by 4 and 3 neither does Z with an empty list.
    -/

    -- Run x with the coins in the list, then with real ones. Also gives the unused coins
    def feed {β : Type} : Prob.Rand β → List Bool → Prob.Rand (β × List Bool)
      | .done b, l => .done (b, l)
      | .flip next, [] => .flip (fun c => feed (next c) [])
      | .flip next, c :: l => feed (next c) l

    -- Same, but when the list is over every coin is false
    def fixed {β : Type} : Prob.Rand β → List Bool → β × List Bool
      | .done b, l => (b, l)
      | .flip next, [] => fixed (next false) []
      | .flip next, c :: l => fixed (next c) l

    def halfFrozen {α : Type} {n : Nat} (z : Machine α n) (l : List Bool) : Machine α n where
      State := z.State × List Bool
      state := (z.state, l)
      step s msg := do
        let ((s', out), l') ← feed (z.step s.1 msg) s.2
        pure ((s', l'), out)

    def frozen {α : Type} {n : Nat} (z : Machine α n) (l : List Bool) : Machine α n where
      State := z.State × List Bool
      state := (z.state, l)
      step s msg :=
        let ((s', out), l') := fixed (z.step s.1 msg) s.2
        pure ((s', l'), out)

    -- `afterEnv` only depends on how `run` goes on
    theorem afterEnv_congr {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E E' : Machine α n) (msg : Message α n) (s : E.State) (s' : E'.State)
        (out : Option (Message α n)) (G : Option Bool → Bool)
        (h : Prob.Pr (run k { w with env := { E with state := s } } (said out)) (fun r => G r.1) =
          Prob.Pr (run k { w with env := { E' with state := s' } } (said out)) (fun r => G r.1)) :
        Prob.Pr (afterEnv k w E msg s out) (fun r => G r.1) =
          Prob.Pr (afterEnv k w E' msg s' out) (fun r => G r.1) := by
      unfold afterEnv
      split
      · rfl
      · rw [Prob.Pr_map, Prob.Pr_map]; exact h

    -- Step 2: with an empty list, nothing changes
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
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          rw [h, h]
          exact Prob.Pr_bind_congr _ _ _ _ _ (fun r => ih _ _ _)

    -- Step 3: one more coin in the list is an average over that coin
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
            · simp only [Prob.Pr_map]; exact ih w (said r.2) r.1 l
          | flip next ihx =>
            cases l with
            | nil => rfl          -- the new coin is exactly the one flipped here
            | cons c l => exact ihx c l
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          rw [h, h, h]
          exact Prob.Pr_bind_avg _ _ _ _ _ (fun r => ih _ _ _ _)

    -- A property that starts to hold from some length on, for each result of x,
    -- has one length that works for all results. Possible because x is a finite tree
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

    -- Step 4: with a long enough list, real coins are never needed
    theorem half_frozen {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (G : Option Bool → Bool) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (s : z.State),
          ∃ N : Nat, ∀ l : List Bool, N ≤ l.length →
            Prob.Pr (run k { w with env := halfFrozen { z with state := s } l } msg)
                (fun r => G r.1) =
              Prob.Pr (run k { w with env := frozen { z with state := s } l } msg)
                (fun r => G r.1) := by
      intro k
      induction k with
      | zero => intro w msg s; exact ⟨0, fun _ _ => rfl⟩
      | succ k ih =>
        intro w msg s
        by_cases hr : resolve w msg.dst = .env
        · simp only [run_env k w _ msg hr]
          simp only [halfFrozen, frozen, bind_assoc, pure_bind]
          generalize z.step s msg = x
          induction x with
          | done r =>
            obtain ⟨N, hN⟩ := ih w (said r.2) r.1
            exact ⟨N, fun l hl => afterEnv_congr _ _ _ _ _ _ _ _ _ (hN l hl)⟩
          | flip next ihx =>
            obtain ⟨N0, h0⟩ := ihx false
            obtain ⟨N1, h1⟩ := ihx true
            refine ⟨max N0 N1 + 1, fun l hl => ?_⟩
            match l, hl with
            | false :: l, hl => exact h0 l (by simp at hl; omega)
            | true :: l, hl => exact h1 l (by simp at hl; omega)
        · obtain ⟨β, x, w', next, h⟩ := run_other k w msg hr
          simp only [h]
          exact common_bound _ _ _ _ (fun r => ih _ _ _)

    -- This is `ax4`
    theorem deterministic_complete {α : Type} {n : Nat} [Inhabited α]
        (A : Machine α n) (π : Prot α n) (S : Machine α n) (F : Prot α n)
        (h : ∃ Z : Machine α n, Prob.Pr (exec π A Z) (fun b => b = some true) ≠
          Prob.Pr (exec F S Z) (fun b => b = some true)) :
        ∃ Zₙ : Machine α n, deterministic Zₙ ∧
          Prob.Pr (exec π A Zₙ) (fun b => b = some true) ≠
            Prob.Pr (exec F S Zₙ) (fun b => b = some true) := by
      obtain ⟨Z, hZ⟩ := h
      apply Classical.byContradiction
      intro hno                    -- suppose no coin-free Z sees a difference
      apply hZ                     -- then Z does not see one either
      let G : Option Bool → Bool := fun b => b = some true
      have hfrozen : ∀ l : List Bool, Prob.Pr (exec π A (frozen Z l)) G =
          Prob.Pr (exec F S (frozen Z l)) G := fun l =>
        Classical.byContradiction fun hne => hno ⟨frozen Z l, ⟨_, fun _ _ => rfl⟩, hne⟩
      simp only [exec, Prob.Pr_map] at hfrozen ⊢
      obtain ⟨N0, h0⟩ := half_frozen Z G MAX_ITER (world π A Z) START_MESSAGE Z.state
      obtain ⟨N1, h1⟩ := half_frozen Z G MAX_ITER (world F S Z) START_MESSAGE Z.state
      -- go back from long lists to the empty one, one coin at a time
      have back : ∀ (d : Nat) (l : List Bool), max N0 N1 ≤ l.length + d →
          Prob.Pr (run MAX_ITER (world π A (halfFrozen Z l)) START_MESSAGE) (fun r => G r.1) =
            Prob.Pr (run MAX_ITER (world F S (halfFrozen Z l)) START_MESSAGE)
              (fun r => G r.1) := by
        intro d
        induction d with
        | zero =>
          intro l hl
          exact (h0 l (by omega)).trans ((hfrozen l).trans (h1 l (by omega)).symm)
        | succ d ih =>
          intro l hl
          have e0 := half_avg Z G MAX_ITER (world π A Z) START_MESSAGE Z.state l
          have e1 := half_avg Z G MAX_ITER (world F S Z) START_MESSAGE Z.state l
          have i0 := ih (l ++ [false]) (by simp; omega)
          have i1 := ih (l ++ [true]) (by simp; omega)
          refine e0.trans (Eq.trans ?_ e1.symm)
          exact congrArg (· / 2) (congr (congrArg _ i0) i1)
      exact (half_nil Z G MAX_ITER (world π A Z) START_MESSAGE Z.state).trans
        ((back (max N0 N1) [] (by simp)).trans
          (half_nil Z G MAX_ITER (world F S Z) START_MESSAGE Z.state).symm)

    @[instance_reducible]
    def createAxiomaticUCSemantic (α : Type) (n : Nat) [Inhabited α] [DecidableEq α] :
      UC.Abstract.UCAxioms where
      Prot  := Prot α n
      Adv   := Machine α n
      Env   := Machine α n
      Msg   := Message α n
      exec  := exec
      execT := execT

      β := beta
      canonical := canonical
      deterministic := deterministic
      ax2 := exec_beta
      ax3 := canonical_correct
      ax4 := deterministic_complete

  end Impl

end UC
