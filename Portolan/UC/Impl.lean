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

      -- Rand is necessary since is computed with coin.
      -- Equivalent to Python generator, where there is an internal state that is iterated over
      -- StateM. Need .run to start execution. Result is a pair with the pure return and the state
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

    def exec {α : Type} {n : Nat} [Inhabited α] (prot: Prot α n) (adv: Machine α n) (env: Machine α n)
      (tape: Abstract.Tape): Option Bool :=
        let world: World α n:= {
          parties := prot.parties,
          func := prot.func,
          adv := adv,
          env := env,
          corrupted_set := corrupted_set }
        ((run MAX_ITER world START_MESSAGE).run (tape, 0)).1.1

    def execT {α : Type} {n : Nat} [Inhabited α] (prot: Prot α n) (adv: Machine α n) (env: Machine α n)
      (tape: Abstract.Tape): List (Message α n) :=
        let world: World α n:= {
          parties := prot.parties,
          func := prot.func,
          adv := adv,
          env := env,
          corrupted_set := corrupted_set }
        ((run MAX_ITER world START_MESSAGE).run (tape, 0)).1.2

    @[instance_reducible]
    def createUcSemantic (α : Type) (n : Nat) (coins: Nat) [Inhabited α] : UC.Abstract.UCSemantics where
      Prot  := Prot α n
      Adv   := Machine α n
      Env   := Machine α n
      Msg   := Message α n
      exec  := exec
      execT := execT
      coins := coins

    def beta {α : Type} {n : Nat} (list : List (Message α n)) : Option Bool :=
            match list.getLast? with
              | none => none
              | some message =>
                match message.kind with
                  | .final b => b
                  | _ => none

    theorem beta_cons {α : Type} {n : Nat} (x : Message α n) (l : List (Message α n)) (b : Bool)
        (h : beta l = some b) : beta (x :: l) = some b := by
      cases l with
      | nil => (
        unfold beta at h             -- replace beta with its own body in hypothesis h
        rw [List.getLast?_nil] at h  -- replace the value known with nil since is know
        cases h                      -- Looks for ways to make this true, failing to find
      )
      | cons y ys => (
          unfold beta                -- unfold in the conclusion
          unfold beta at h           -- unfold in h
          rw [List.getLast?_cons_cons]
          exact h
      )

    theorem beta_append {α : Type} {n : Nat} (p l : List (Message α n)) (b : Bool)
        (h : beta l = some b) : beta (p ++ l) = some b := by
      induction p with
      | nil => exact h
      | cons x xs ih => exact beta_cons x (xs ++ l) b ih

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

    theorem run_beta {α : Type} {n : Nat} [Inhabited α] :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (st : Nat × Nat),
        beta ((run k w msg).run st).1.2 = ((run k w msg).run st).1.1 := by
          intro k
          induction k with
          | zero => (
              intro w msg st      -- let them be any value
              obtain ⟨t, p⟩ := st -- split st out to make the values visible from name
              rfl                 -- check they are the same
          )
          | succ k ih => ( -- inductive hypothesis after base case k = 0
              intro w msg st      -- let them be any value
              simp only [run, StateT.run, bind,
                          StateT.bind, pure]    -- unfold multiple at a time
              generalize resolve w msg.dst = e  -- call it e, forget what it was
              split                             -- divide return statement in cases
              rename_i r st' hstep              -- give readable names
              obtain ⟨s', out⟩ := r             -- r is the pair (s', out)
              cases out with                    -- by cases on out
              | none => exact (beta_zView _ _ _ _ (by simp)).trans (ih _ _ st')
              | some next =>
                simp only                                     -- tidy the goal
                generalize hk : next.kind = kind              -- name it, and keep fact hk
                cases e <;> cases kind <;> first
                  | exact (beta_zView _ _ _ _ (by simp [hk])).trans (ih _ _ st')
                  | simp [beta, StateT.pure, pure, hk]        -- branch B
                )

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

    -- One round of `run`, once we know who runs (e) and what its step gives
    theorem run_round {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (msg : Message α n) (st st' : Nat × Nat) (e : Endpoint n) (s' : (get w e).State)
        (out : Option (Message α n)) (he : resolve w msg.dst = e)
        (hs : (get w e).step (get w e).state msg st = ((s', out), st')) :
        let w' : World α n := set w e { get w e with state := s' }
        let next : Message α n :=
          out.getD { src := e, dst := .env, kind := .wake, payload := default }
        (run (k + 1) w msg).run st =
          match (generalizing := false) e, next.kind with
          | .env, .final b => ((some b, [msg, next]), st')
          | _, _ =>
            ((((run k w' next).run st').1.1, zView e msg next ++ ((run k w' next).run st').1.2),
              ((run k w' next).run st').2) := by
      subst he
      simp only [run, StateT.run, bind, StateT.bind, pure, hs]
      cases out with
      | none => simp only [Option.getD]; split <;> first | contradiction | rfl
      | some next =>
        simp only [Option.getD]
        clear hs
        revert s'
        generalize resolve w msg.dst = e
        generalize next.kind = kind
        intro s'
        cases e <;> cases kind <;> rfl

    -- A round where Z does not run: same thing happens for every environment E
    theorem run_other {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (msg : Message α n) (st : Nat × Nat) (hr : resolve w msg.dst ≠ .env) :
        ∃ (w' : World α n) (next : Message α n) (st' : Nat × Nat), ∀ E : Machine α n,
          (run (k + 1) { w with env := E } msg).run st =
            (run k { w' with env := E } next).run st' := by
      generalize he : resolve w msg.dst = e at hr
      rcases hstep : (get w e).step (get w e).state msg st with ⟨⟨s', out⟩, st'⟩
      refine ⟨set w e { get w e with state := s' },
        out.getD { src := e, dst := .env, kind := .wake, payload := default }, st', fun E => ?_⟩
      cases e with
      | env => exact absurd rfl hr
      | party i => exact run_round k { w with env := E } msg st st' (.party i) s' out he hstep
      | func => exact run_round k { w with env := E } msg st st' .func s' out he hstep
      | adv => exact run_round k { w with env := E } msg st st' .adv s' out he hstep

    -- What Z effectively says: staying silent counts as a wake message to itself
    def said {α : Type} {n : Nat} [Inhabited α] (out : Option (Message α n)) : Message α n :=
      out.getD { src := .env, dst := .env, kind := .wake, payload := default }

    -- A round where Z runs, without coins, and does not stop
    theorem run_env {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (st : Nat × Nat) (s' : E.State)
        (out : Option (Message α n)) (hr : resolve w msg.dst = .env)
        (hs : E.step E.state msg = pure (s', out))
        (hf : ∀ b : Bool, (said out).kind ≠ .final b) :
        ((run (k + 1) { w with env := E } msg).run st).1 =
          (((run k { w with env := { E with state := s' } } (said out)).run st).1.1,
            msg :: said out ::
              ((run k { w with env := { E with state := s' } } (said out)).run st).1.2) := by
      have hround := run_round k { w with env := E } msg st st .env s' out hr (congrFun hs st)
      simp only at hround
      rw [hround]
      split
      · rename_i b _ h; exact absurd h (hf b)
      · rfl

    -- A round where Z runs, without coins, and gives its final bit
    theorem run_env_final {α : Type} {n : Nat} [Inhabited α] (k : Nat) (w : World α n)
        (E : Machine α n) (msg : Message α n) (st : Nat × Nat) (s' : E.State)
        (out : Option (Message α n)) (b : Bool) (hr : resolve w msg.dst = .env)
        (hs : E.step E.state msg = pure (s', out))
        (hf : (said out).kind = .final b) :
        ((run (k + 1) { w with env := E } msg).run st).1 = (some b, [msg, said out]) := by
      have hround := run_round k { w with env := E } msg st st .env s' out hr (congrFun hs st)
      simp only at hround
      rw [hround]
      split
      · rename_i b' _ h
        have hbb : b = b' := MsgKind.final.inj (hf.symm.trans h)
        rw [hbb]; rfl
      · rename_i h; exact absurd hf (h b rfl)

    -- "Z, starting in state s, gives exactly the answers written in the script"
    def follows {α : Type} {n : Nat} [Inhabited α] {S : Type}
        (f : S → Message α n → S × Option (Message α n)) : S → List (Message α n) → Prop
      | _, [] => True
      | _, [_] => False
      | s, i :: o :: rest =>
        said (f s i).2 = o ∧ ((∃ b : Bool, o.kind = .final b) → rest = []) ∧
          follows f (f s i).1 rest

    -- Every trace of a coin-free Z is a script that Z follows
    theorem run_follows {α : Type} {n : Nat} [Inhabited α] (z : Machine α n)
        (f : z.State → Message α n → z.State × Option (Message α n))
        (hz : ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m)) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (st : Nat × Nat) (s : z.State),
          follows f s ((run k { w with env := { z with state := s } } msg).run st).1.2 := by
      intro k
      induction k with
      | zero => intro w msg st s; exact True.intro
      | succ k ih =>
        intro w msg st s
        by_cases hr : resolve w msg.dst = .env
        · by_cases hf : ∃ b : Bool, (said (f s msg).2).kind = .final b
          · obtain ⟨b, hb⟩ := hf
            rw [run_env_final k w { z with state := s } msg st (f s msg).1 (f s msg).2 b
              hr (hz s msg) hb]
            exact ⟨rfl, fun _ => rfl, True.intro⟩
          · rw [run_env k w { z with state := s } msg st (f s msg).1 (f s msg).2
              hr (hz s msg) (fun b hb => hf ⟨b, hb⟩)]
            exact ⟨rfl, fun h => absurd h hf, ih _ _ _ _⟩
        · obtain ⟨w', next, st', h⟩ := run_other k w msg st hr
          rw [h]
          exact ih _ _ _ _

    -- Z and the replaying Z, run side by side. `m` is the whole script, `l` what is left of it
    theorem lockstep {α : Type} {n : Nat} [Inhabited α] [DecidableEq α] (z : Machine α n)
        (f : z.State → Message α n → z.State × Option (Message α n))
        (hz : ∀ (s : z.State) (m : Message α n), z.step s m = pure (f s m))
        (m : List (Message α n)) (b : Bool) (hm : beta m = some b) :
        ∀ (k : Nat) (w : World α n) (msg : Message α n) (st : Nat × Nat) (s : z.State)
          (l : List (Message α n)), follows f s l → beta l = some b →
          (((run k { w with env := { z with state := s } } msg).run st).1.2 = l ↔
            ((run k { w with env := { canonical m with state := l } } msg).run st).1.2 = l) ∧
          (((run k { w with env := { canonical m with state := l } } msg).run st).1.1 = some b ↔
            ((run k { w with env := { canonical m with state := l } } msg).run st).1.2 = l) := by
      intro k
      induction k with
      | zero =>
        intro w msg st s l _ hb
        have hl : [] ≠ l := by intro h; subst h; simp [beta] at hb
        exact ⟨Iff.rfl, fun h => (by cases h), fun h => absurd h hl⟩
      | succ k ih =>
        intro w msg st s l hl hb
        by_cases hr : resolve w msg.dst = .env
        · match l, hl, hb with
          | [], _, hb => simp [beta] at hb
          | i :: o :: rest, ⟨ho, hend, hrest⟩, hb =>
            by_cases hi : i = msg
            · -- Z receives what the script says: both give the same answer
              subst hi
              have hc : (canonical m).step (i :: o :: rest) i = pure (rest, some o) := by
                simp [canonical]
              by_cases hf : ∃ b' : Bool, o.kind = .final b'
              · obtain ⟨b', hb'⟩ := hf
                have hnil : rest = [] := hend ⟨b', hb'⟩
                subst hnil
                have hbb : b' = b := by simpa [beta, hb'] using hb
                subst hbb
                rw [run_env_final k w { z with state := s } i st (f s i).1 (f s i).2 b'
                    hr (hz s i) (by rw [ho]; exact hb'),
                  run_env_final k w { canonical m with state := i :: o :: [] } i st
                    [] (some o) b' hr hc hb', ho]
                simp [said]
              · have hb2 : beta rest = some b := by
                  rw [← beta_zView .env i o rest (fun b' _ h => hf ⟨b', h⟩)]; exact hb
                rw [run_env k w { z with state := s } i st (f s i).1 (f s i).2
                    hr (hz s i) (by rw [ho]; exact fun b' h => hf ⟨b', h⟩),
                  run_env k w { canonical m with state := i :: o :: rest } i st
                    rest (some o) hr hc (fun b' h => hf ⟨b', h⟩), ho]
                have := ih w o st (f s i).1 rest hrest hb2
                simpa [said] using this
            · -- Z receives something else: the replaying Z stops with the opposite bit
              have hc : (canonical m).step (i :: o :: rest) msg = pure ([], some
                  { src := .env, dst := .env, kind := .final (!b), payload := default }) := by
                simp [canonical, hi, hm]
              have hne : msg ≠ i := fun h => hi h.symm
              rw [run_env_final k w { canonical m with state := i :: o :: rest } msg st
                [] _ (!b) hr hc rfl]
              constructor
              · constructor
                · intro h
                  by_cases hf : ∃ b' : Bool, (said (f s msg).2).kind = .final b'
                  · obtain ⟨b', hb'⟩ := hf
                    rw [run_env_final k w { z with state := s } msg st (f s msg).1 (f s msg).2
                      b' hr (hz s msg) hb'] at h
                    exact absurd (List.cons.inj h).1 hne
                  · rw [run_env k w { z with state := s } msg st (f s msg).1 (f s msg).2
                      hr (hz s msg) (fun b' h => hf ⟨b', h⟩)] at h
                    exact absurd (List.cons.inj h).1 hne
                · intro h; exact absurd (List.cons.inj h).1 hne
              · constructor
                · intro h; cases b <;> simp at h
                · intro h; exact absurd (List.cons.inj h).1 hne
        · obtain ⟨w', next, st', h⟩ := run_other k w msg st hr
          rw [h, h]
          exact ih _ _ _ _ _ hl hb

    theorem canonical_correct {α : Type} {n : Nat} [Inhabited α] [DecidableEq α]
        (z : Machine α n) (m : List (Message α n)) (hz : deterministic z)
        (hm : ∃ (p : Prot α n) (a : Machine α n) (t : Abstract.Tape), execT p a z t = m)
        (hdone : beta m ≠ none) (p : Prot α n) (a : Machine α n) (t : Abstract.Tape) :
        (execT p a z t = m ↔ execT p a (canonical m) t = m) ∧
          (exec p a (canonical m) t = beta m ↔ execT p a (canonical m) t = m) := by
      obtain ⟨f, hf⟩ := hz
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hdone
      have hfol : follows f z.state m := by
        obtain ⟨p', a', t', h⟩ := hm
        rw [← h]
        exact run_follows z f hf MAX_ITER ⟨p'.parties, p'.func, a', z, corrupted_set⟩
          START_MESSAGE (t', 0) z.state
      rw [hb]
      exact lockstep z f hf m b hb MAX_ITER ⟨p.parties, p.func, a, z, corrupted_set⟩
        START_MESSAGE (t, 0) z.state m hfol hb

    @[instance_reducible]
    def createAxiomaticUCSemantic (α : Type) (n : Nat) (coins: Nat) [Inhabited α] [DecidableEq α] :
      UC.Abstract.UCAxioms where
      Prot  := Prot α n
      Adv   := Machine α n
      Env   := Machine α n
      Msg   := Message α n
      exec  := exec
      execT := execT
      coins := coins

      β := beta
      canonical := canonical
      deterministic := deterministic
      ax2 := fun p a z t => run_beta _ _ _ _
      ax3 := canonical_correct
      ax4 := sorry


  end Impl

end UC
