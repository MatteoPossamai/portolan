import Portolan.UC.Impl

/-! Attack: Z wastes messages, to find out which world is slower.

    Real world: the party answers Z directly. Ideal world: it asks F first, so it needs 2 more
    messages. If runs are cut at a fixed length, Z can wait until only the faster world has time
    to answer. The bug: security was defined on runs with a fixed limit.
-/

set_option autoImplicit false

namespace Attacks.WaitingZ

  open UC.Impl Prob

  /-- Never says anything -/
  def silent : Machine Bool 1 where
    State := Unit
    state := ()
    step s _ := pure (s, none)

  /-- The party answers at once -/
  def direct : Prot Bool 1 where
    parties _ := {
      State := Unit
      state := ()
      step := fun s _ => pure (s, some ⟨.party 0, .env, .normal, true⟩) }
    func := silent

  /-- The party asks F, then answers -/
  def viaF : Prot Bool 1 where
    parties _ := {
      State := Unit
      state := ()
      step := fun s m => pure (s, match m.src with
        | .func => some ⟨.party 0, .env, .normal, true⟩
        | _ => some ⟨.party 0, .func, .normal, true⟩) }
    func := {
      State := Unit
      state := ()
      step := fun s _ => pure (s, some ⟨.func, .party 0, .normal, true⟩) }

  /-- Stays silent c times, then calls the party. Answers 1 when the party replies -/
  def waiter (c : Nat) : Machine Bool 1 where
    State := Nat
    state := c
    step c m := match m.kind with
      | .normal => pure (c, some ⟨.env, .env, .final true, false⟩)
      | _ => match c with
        | 0 => pure (0, some ⟨.env, .party 0, .normal, false⟩)
        | c + 1 => pure (c, none)

  /-- Why the attack is real: with at most 13 messages, waiting 10 times tells the worlds apart -/
  theorem cut_runs_differ : exec 13 direct silent (waiter 10) = pure (some true) ∧
      exec 13 viaF silent (waiter 10) = pure none := ⟨rfl, rfl⟩

  /-- If Z answers 1 within d messages without waiting, it does within c + d messages when it
  waits c times -/
  theorem waits (p : Prot Bool 1) (A : Machine Bool 1) (d : Nat)
      (h0 : ∀ msg : Message Bool 1, msg.dst = .env → msg.kind ≠ .normal →
        Pr (run d (world p A (waiter 0)) msg) (fun r => r.1 = some true) = 1) (c : Nat) :
      ∀ msg : Message Bool 1, msg.dst = .env → msg.kind ≠ .normal →
        Pr (run (c + d) (world p A (waiter c)) msg) (fun r => r.1 = some true) = 1 := by
    induction c with
    | zero => simpa using h0
    | succ c ih =>
      intro msg hd hk
      have hs : (waiter (c + 1)).step (c + 1) msg = pure (c, none) := by
        obtain ⟨s, d, k, p⟩ := msg; cases k <;> simp_all [waiter]
      have h1 := run_env_pure (c + d) (world p A (waiter (c + 1))) (waiter (c + 1)) msg c none
        (by simp [resolve, hd]) hs
      have h2 := afterEnv_go (c + d) (world p A (waiter (c + 1))) (waiter (c + 1)) msg c none
        (by simp [outgoing])
      rw [show c + 1 + d = (c + d) + 1 by omega]
      exact ((congrArg (fun x => Pr x _) (h1.trans h2)).trans (Pr_map _ _ _)).trans
        (ih _ rfl (by simp [outgoing]))

  /-- A sure answer in a cut run is a sure answer in the full run -/
  theorem sure (p : Prot Bool 1) (A Z : Machine Bool 1) (k : Nat)
      (h : Pr (run k (world p A Z) startMessage) (fun r => r.1 = some true) = 1) :
      prExec p A Z true = 1 :=
    le_antisymm (ciSup_le fun j => by exact_mod_cast (Pr_range _ _).2) (by
      have := le_prRun k (world p A Z) startMessage (fun r => r.1 = some true)
      rw [h] at this; exact_mod_cast this)

  /-- However long Z waits, it answers 1 in both worlds, for every attacker and simulator -/
  theorem waiting_is_useless (A S : Machine Bool 1) (c : Nat) :
      prExec direct A (waiter c) true = prExec viaF S (waiter c) true := by
    rw [sure _ _ _ _ (waits direct A 3 ?_ c _ rfl (by simp [startMessage])),
      sure _ _ _ _ (waits viaF S 5 ?_ c _ rfl (by simp [startMessage]))]
    all_goals
      rintro ⟨s, d, k, p⟩ hd hk
      subst hd
      cases k <;> first | exact absurd rfl hk | rfl

end Attacks.WaitingZ
