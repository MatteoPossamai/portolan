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
      deriving Repr, BEq

    inductive MsgKind where
      | initial
      | normal
      | wake
      | final (b : Bool)     -- the bit exists only when final
      deriving Repr, BEq

    structure Message (α : Type) (n: Nat) where
      src: Endpoint n
      dst: Endpoint n
      kind: MsgKind
      payload: α
      deriving Repr, BEq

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

    def canonical {α : Type} [Inhabited α] [BEq α] {n : Nat} (l : List (Message α n)) : Machine α n where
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

    @[instance_reducible]
    def createAxiomaticUCSemantic (α : Type) (n : Nat) (coins: Nat) [Inhabited α] [BEq α] :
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
      ax3 := sorry
      ax4 := sorry


  end Impl

end UC
