set_option autoImplicit false

namespace Prob

  /-- A computation that can flip coins, drawn as a tree:

        coin              flip
                         /    \
                 done false   done true

    Every flip is a new branch, so coins never run out and nobody can use up
    the coins of somebody else.
  -/
  inductive Rand (β : Type) : Type where
    | done (b : β)                      -- finished, with result b
    | flip (next : Bool → Rand β)       -- flip a coin, then go on with `next coin`

  namespace Rand

    /-- Run x, then give its result to f -/
    def bind {β γ : Type} : Rand β → (β → Rand γ) → Rand γ
      | done b, f => f b
      | flip next, f => flip (fun c => (next c).bind f)

    /-- Allows the `do` notation -/
    instance : Monad Rand where
      pure := done
      bind := bind

    /-- Run x once, reading the coins from an endless stream: coin i is `stream i` -/
    def sample {β : Type} : Rand β → (Nat → Bool) → β
      | done b, _ => b
      | flip next, stream => (next (stream 0)).sample (fun i => stream (i + 1))

  end Rand

  /-- Flips a coin, and works as a source of randomness
    Usage:
      let b1 ← coin
      let b2 ← coin
  -/
  def coin : Rand Bool := .flip .done

  /-- Pr x E: exact probability that the result of x satisfies E
  At a flip, it is the average of the two branches -/
  def Pr {β : Type} : Rand β → (β → Bool) → Rat
    | .done b, E => if E b then 1 else 0
    | .flip next, E => (Pr (next false) E + Pr (next true) E) / 2

  /-- a and b differ by at most ε -/
  def Close (ε a b : Rat) : Prop := a - b ≤ ε ∧ b - a ≤ ε

  /-- Every possible result of x satisfies P -/
  def Always {β : Type} : Rand β → (β → Prop) → Prop
    | .done b, P => P b
    | .flip next, P => ∀ c : Bool, Always (next c) P

  /-! Facts about `Rand` -/

  /-- Doing nothing at the end changes nothing. Same for the order of the brackets -/
  instance : LawfulMonad Rand := LawfulMonad.mk'
    (id_map := by
      intro β x
      induction x with
      | done b => rfl
      | flip next ih => exact congrArg Rand.flip (funext ih))
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := by
      intro β γ δ x f g
      induction x with
      | done b => rfl
      | flip next ih => exact congrArg Rand.flip (funext ih))

  /-- First run x, then f and g: if f and g agree on each result, the totals agree -/
  theorem Pr_bind_congr {β γ δ : Type} (x : Rand β) (f : β → Rand γ) (g : β → Rand δ)
      (E : γ → Bool) (E' : δ → Bool) (h : ∀ b : β, Pr (f b) E = Pr (g b) E') :
      Pr (x >>= f) E = Pr (x >>= g) E' := by
    induction x with
    | done b => exact h b
    | flip next ih =>
      show (Pr (next false >>= f) E + Pr (next true >>= f) E) / 2 =
        (Pr (next false >>= g) E' + Pr (next true >>= g) E') / 2
      rw [ih false, ih true]

  /-- Same idea, when f is the average of g and h -/
  theorem Pr_bind_avg {β γ : Type} (x : Rand β) (f g h : β → Rand γ) (E : γ → Bool)
      (H : ∀ b : β, Pr (f b) E = (Pr (g b) E + Pr (h b) E) / 2) :
      Pr (x >>= f) E = (Pr (x >>= g) E + Pr (x >>= h) E) / 2 := by
    induction x with
    | done b => exact H b
    | flip next ih =>
      show (Pr (next false >>= f) E + Pr (next true >>= f) E) / 2 =
        ((Pr (next false >>= g) E + Pr (next true >>= g) E) / 2 +
          (Pr (next false >>= h) E + Pr (next true >>= h) E) / 2) / 2
      rw [ih false, ih true]
      grind

  /-- Changing the result with f, then checking E, is checking E after f -/
  theorem Pr_map {β γ : Type} (x : Rand β) (f : β → γ) (E : γ → Bool) :
      Pr (f <$> x) E = Pr x (fun b => E (f b)) := by
    induction x with
    | done b => rfl
    | flip next ih =>
      show (Pr (f <$> next false) E + Pr (f <$> next true) E) / 2 = _
      rw [ih false, ih true]; rfl

  /-- First run x, then f or g: if g is at least as likely on each result, so is the total -/
  theorem Pr_bind_le {β γ δ : Type} (x : Rand β) (f : β → Rand γ) (g : β → Rand δ)
      (E : γ → Bool) (E' : δ → Bool) (h : ∀ b : β, Pr (f b) E ≤ Pr (g b) E') :
      Pr (x >>= f) E ≤ Pr (x >>= g) E' := by
    induction x with
    | done b => exact h b
    | flip next ih =>
      show (Pr (next false >>= f) E + Pr (next true >>= f) E) / 2 ≤
        (Pr (next false >>= g) E' + Pr (next true >>= g) E') / 2
      have := ih false; have := ih true; grind

  /-- If E implies E', then E' is at least as likely -/
  theorem Pr_mono {β : Type} (x : Rand β) (E E' : β → Bool)
      (h : ∀ b : β, E b = true → E' b = true) : Pr x E ≤ Pr x E' := by
    induction x with
    | done b => have := h b; simp only [Pr]; grind
    | flip next ih => have := ih false; have := ih true; simp only [Pr]; grind

  /-- Two events that agree on every possible result have the same probability -/
  theorem Pr_congr {β : Type} (x : Rand β) (E E' : β → Bool)
      (h : Always x (fun b => E b = E' b)) : Pr x E = Pr x E' := by
    induction x with
    | done b => simp only [Always] at h; simp only [Pr, h]
    | flip next ih => simp only [Pr, ih false (h false), ih true (h true)]

  /-- What never happens has probability 0 -/
  theorem Pr_zero {β : Type} (x : Rand β) (E : β → Bool)
      (h : Always x (fun b => E b = false)) : Pr x E = 0 := by
    induction x with
    | done b => simp only [Always] at h; simp [Pr, h]
    | flip next ih => simp only [Pr, ih false (h false), ih true (h true)]; grind

  theorem Always_mono {β : Type} (x : Rand β) (P Q : β → Prop) (h : ∀ b : β, P b → Q b)
      (hx : Always x P) : Always x Q := by
    induction x with
    | done b => exact h b hx
    | flip next ih => exact fun c => ih c (hx c)

  theorem Always_bind {β γ : Type} (x : Rand β) (f : β → Rand γ) (P : γ → Prop)
      (h : ∀ b : β, Always (f b) P) : Always (x >>= f) P := by
    induction x with
    | done b => exact h b
    | flip next ih => exact fun c => ih c

  theorem Always_map {β γ : Type} (x : Rand β) (f : β → γ) (P : γ → Prop)
      (h : Always x (fun b => P (f b))) : Always (f <$> x) P := by
    induction x with
    | done b => exact h
    | flip next ih => exact fun c => ih c (h c)

  /-- Coins that nobody looks at change nothing -/
  theorem Pr_const {β γ : Type} (x : Rand β) (y : Rand γ) (E : γ → Bool) :
      Pr (x >>= fun _ => y) E = Pr y E := by
    induction x with
    | done b => rfl
    | flip next ih =>
      show (Pr (next false >>= _) E + Pr (next true >>= _) E) / 2 = _
      rw [ih, ih]; grind

  /-- The order of the brackets does not matter -/
  theorem Pr_assoc {β γ δ : Type} (x : Rand β) (f : β → Rand γ) (g : γ → Rand δ)
      (E : δ → Bool) : Pr ((x >>= f) >>= g) E = Pr (x >>= fun b => f b >>= g) E := by
    rw [bind_assoc]

  /-- A probability is between 0 and 1 -/
  theorem Pr_range {β : Type} (x : Rand β) (E : β → Bool) : 0 ≤ Pr x E ∧ Pr x E ≤ 1 := by
    induction x with
    | done b => simp only [Pr]; split <;> decide
    | flip next ih => have := ih false; have := ih true; simp only [Pr]; grind

end Prob
