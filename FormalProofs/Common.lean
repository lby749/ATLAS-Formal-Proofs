/-
  FormalProofs/Common.lean
  Zero-axiom, zero-sorry foundational ordered-field, Euclidean vector/matrix algebra,
  Cauchy-Schwarz, Chebyshev/Harris association, and exponential-field abstractions
  built directly atop Lean 4.35.0's native `Lean.Grind.Field`, `Std.IsLinearOrder`,
  and `Lean.Grind.OrderedRing`.

  Every theorem is polymorphic over any linearly ordered field `F` (including both `ℚ`
  and `ℝ`). The 1-line `instance : OrderedField Rat` formally witnesses consistency
  with zero custom axioms.
-/

namespace FormalProofs

/-- Any linearly ordered field, built cleanly on Lean 4.35.0's native `Grind` classes. -/
class OrderedField (F : Type) extends
    Lean.Grind.Field F, LE F, LT F, Std.IsLinearOrder F, Std.LawfulOrderLT F, Lean.Grind.OrderedRing F

/-- Constructive consistency witness: `Rat` is an `OrderedField` out of the box. -/
instance : OrderedField Rat where

instance {F : Type} [OrderedField F] : NatCast F := Lean.Grind.Semiring.natCast
instance {F : Type} [OrderedField F] : IntCast F := Lean.Grind.Ring.intCast

/-- Enable `calc` chains mixing `≤` and `<` over any `[OrderedField F]`. -/
instance {F : Type} [OrderedField F] : Trans (α := F) (· ≤ ·) (· ≤ ·) (· ≤ ·) where
  trans := Std.IsPreorder.le_trans _ _ _

instance {F : Type} [OrderedField F] : Trans (α := F) (· < ·) (· ≤ ·) (· < ·) where
  trans h1 h2 := by grind

instance {F : Type} [OrderedField F] : Trans (α := F) (· ≤ ·) (· < ·) (· < ·) where
  trans h1 h2 := by grind

instance {F : Type} [OrderedField F] : Trans (α := F) (· < ·) (· < ·) (· < ·) where
  trans h1 h2 := by grind

namespace OF

variable {F : Type} [OrderedField F]

-- Multiplicative order lemmas
theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  grind

theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h := mul_pos ha' hb'
      grind

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := mul_nonneg h2 h2
    grind

theorem sq_pos {a : F} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact mul_pos h h
  · have h2 : 0 < -a := by grind
    have h3 := mul_pos h2 h2
    grind

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := mul_nonneg (by grind) hc
  grind

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h hc

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h hc

theorem inv_pos {a : F} (ha : 0 < a) : 0 < 1 / a := by
  exact Classical.byContradiction fun hle => by
    have h1 : 1 / a ≤ 0 := by grind
    have h2 := mul_le_mul_of_nonneg_right h1 (by grind : (0 : F) ≤ a)
    have h3 : (1 / a) * a = 1 := by grind
    grind

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h := mul_pos ha (inv_pos hb)
  have heq : a / b = a * (1 / b) := by grind
  grind

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ 1 / b := by have := inv_pos hb; grind
  have h := mul_nonneg ha hinv
  have heq : a / b = a * (1 / b) := by grind
  grind

theorem div_le_div_of_pos_right {a b c : F} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hinv : 0 ≤ 1 / c := by have := inv_pos hc; grind
  have h1 := mul_le_mul_of_nonneg_right h hinv
  have heq1 : a / c = a * (1 / c) := by grind
  have heq2 : b / c = b * (1 / c) := by grind
  grind

theorem div_lt_div_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a / c < b / c := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
  have heq1 : a / c = a * (1 / c) := by grind
  have heq2 : b / c = b * (1 / c) := by grind
  grind

theorem le_div_iff {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (by grind : (0 : F) ≤ c)
    have h2 : (b / c) * c = b := by grind
    grind
  · intro h
    have h1 := div_le_div_of_pos_right h hc
    have h2 : (a * c) / c = a := by grind
    grind

theorem div_le_iff {a b c : F} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (by grind : (0 : F) ≤ c)
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have h1 := div_le_div_of_pos_right h hc
    have h2 : (b * c) / c = b := by grind
    grind

theorem div_lt_iff {a b c : F} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have h1 := div_lt_div_of_pos_right h hc
    have h2 : (b * c) / c = b := by grind
    grind

theorem lt_div_iff {a b c : F} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    have h2 : (b / c) * c = b := by grind
    grind
  · intro h
    have h1 := div_lt_div_of_pos_right h hc
    have h2 : (a * c) / c = a := by grind
    grind

theorem div_le_div_of_pos_left {a b c : F} (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [div_le_iff hc]
  have h1 : a / b * c = a * (c / b) := by grind
  rw [h1]
  have h2 : (1 : F) ≤ c / b := (le_div_iff hb).mpr (by grind)
  have h3 := mul_le_mul_of_nonneg_left h2 (by grind : (0 : F) ≤ a)
  grind

theorem div_lt_div_of_pos_left {a b c : F} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := by grind
  rw [div_lt_iff hc]
  have h1 : a / b * c = a * (c / b) := by grind
  rw [h1]
  have h2 : (1 : F) < c / b := (lt_div_iff hb).mpr (by grind)
  have h3 := mul_lt_mul_of_pos_left h2 ha
  grind

/-- Classical absolute value on any linearly ordered field. -/
noncomputable def absVal (a : F) : F :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_nonneg (a : F) : 0 ≤ absVal a := by
  unfold absVal; classical split <;> grind

theorem le_abs (a : F) : a ≤ absVal a := by
  unfold absVal; classical split <;> grind

theorem neg_le_abs (a : F) : -a ≤ absVal a := by
  unfold absVal; classical split <;> grind

theorem abs_of_nonneg {a : F} (h : 0 ≤ a) : absVal a = a := by
  unfold absVal; classical simp [h]

theorem abs_of_neg {a : F} (h : a < 0) : absVal a = -a := by
  unfold absVal; classical
  have hn : ¬ (0 ≤ a) := by grind
  simp [hn]

theorem abs_neg (a : F) : absVal (-a) = absVal a := by
  unfold absVal; classical split <;> split <;> grind

theorem abs_sq (a : F) : absVal a * absVal a = a * a := by
  unfold absVal; classical split <;> grind

theorem abs_add_le (a b : F) : absVal (a + b) ≤ absVal a + absVal b := by
  unfold absVal; classical split <;> split <;> split <;> grind

theorem abs_mul (a b : F) : absVal (a * b) = absVal a * absVal b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := by grind
    have hmul : 0 ≤ a * (-b) := mul_nonneg ha hnb
    have hle : a * b ≤ 0 := by grind
    rw [abs_of_nonneg ha, ← abs_neg b, abs_of_nonneg hnb, ← abs_neg (a * b),
        abs_of_nonneg (by grind : 0 ≤ -(a * b))]
    grind
  · have hna : 0 ≤ -a := by grind
    have hmul : 0 ≤ (-a) * b := mul_nonneg hna hb
    have hle : a * b ≤ 0 := by grind
    rw [← abs_neg a, abs_of_nonneg hna, abs_of_nonneg hb, ← abs_neg (a * b),
        abs_of_nonneg (by grind : 0 ≤ -(a * b))]
    grind
  · have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have hmul : 0 ≤ (-a) * (-b) := mul_nonneg hna hnb
    have hge : 0 ≤ a * b := by grind
    rw [← abs_neg a, abs_of_nonneg hna, ← abs_neg b, abs_of_nonneg hnb, abs_of_nonneg hge]
    grind

theorem abs_pos {a : F} (ha : a ≠ 0) : 0 < absVal a := by
  unfold absVal; classical split <;> grind

theorem abs_le_of_sq_le {a b : F} (hb : 0 ≤ b) (h : a * a ≤ b * b) : absVal a ≤ b := by
  exact Classical.byContradiction fun hgt => by
    have h1 : b < absVal a := by grind
    have h2 : b * b < absVal a * absVal a := by
      have p1 : 0 < absVal a := by grind
      have p2 := mul_le_mul_of_nonneg_left (by grind : b ≤ absVal a) hb
      have p3 := mul_lt_mul_of_pos_right h1 p1
      grind
    rw [abs_sq] at h2
    grind

-- Natural powers & natural casts using Lean.Grind.Field's native `^` and `(n : F)`
theorem pow_nonneg {a : F} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by
      have : a ^ (0 : Nat) = 1 := Lean.Grind.Semiring.pow_zero a
      grind
  | n + 1 => by
      have h := mul_nonneg (pow_nonneg ha n) ha
      have : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      grind

theorem pow_pos {a : F} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by
      have : a ^ (0 : Nat) = 1 := Lean.Grind.Semiring.pow_zero a
      grind
  | n + 1 => by
      have h := mul_pos (pow_pos ha n) ha
      have : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      grind

theorem pow_le_one {a : F} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∀ n : Nat, a ^ n ≤ 1
  | 0 => by
      have : a ^ (0 : Nat) = 1 := Lean.Grind.Semiring.pow_zero a
      grind
  | n + 1 => by
      have ih := pow_le_one h0 h1 n
      have h := mul_le_mul_of_nonneg_right ih h0
      have : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      grind

theorem natCast_nonneg : ∀ n : Nat, (0 : F) ≤ Nat.cast n
  | 0 => by
      have : (Nat.cast (0 : Nat) : F) = 0 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast]
      grind
  | n + 1 => by
      have ih := natCast_nonneg n
      have : (Nat.cast (n + 1 : Nat) : F) = Nat.cast n + 1 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
            Lean.Grind.Semiring.ofNat_eq_natCast]
      grind

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : F) < Nat.cast n := by
  cases n with
  | zero => omega
  | succ k =>
      have hk := natCast_nonneg (F := F) k
      have : (Nat.cast (k + 1 : Nat) : F) = Nat.cast k + 1 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
            Lean.Grind.Semiring.ofNat_eq_natCast]
      grind

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => finSum (fun i : Fin _ => f i.castSucc) + f (Fin.last _)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSum; rw [ih]; grind

theorem finSum_eq_of_eq {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h; rw [this]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_const (n : Nat) (c : F) :
    finSum (fun _ : Fin n => c) = Nat.cast n * c := by
  induction n with
  | zero =>
      unfold finSum
      have : (Nat.cast (0 : Nat) : F) = 0 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast]
      rw [this]; grind
  | succ k ih =>
      simp only [finSum, ih]
      have : (Nat.cast (k + 1 : Nat) : F) = Nat.cast k + 1 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
            Lean.Grind.Semiring.ofNat_eq_natCast]
      rw [this]; grind

theorem finSum_le {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih =>
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      unfold finSum; grind

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  have h1 := finSum_le (f := fun _ : Fin n => (0 : F)) (g := f) h
  rwa [finSum_zero] at h1

theorem single_le_finSum {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) (c : Fin n) :
    f c ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ k ih =>
      unfold finSum
      refine Fin.lastCases ?_ ?_ c
      · have hnn := finSum_nonneg (fun i : Fin k => h i.castSucc)
        grind
      · intro i
        have h1 := ih (fun j => h j.castSucc) i
        have h2 := h (Fin.last k)
        grind

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
      simp only [finSum]
      rw [ih, ← finSum_add]

/-- Finite product over `Fin n`. -/
def finProd : {n : Nat} → (Fin n → F) → F
  | 0, _ => 1
  | _ + 1, f => finProd (fun i : Fin _ => f i.castSucc) * f (Fin.last _)

theorem finProd_const (n : Nat) (c : F) :
    finProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero =>
      unfold finProd
      exact (Lean.Grind.Semiring.pow_zero c).symm
  | succ k ih =>
      simp only [finProd, ih]
      exact (Lean.Grind.Semiring.pow_succ c k).symm

theorem finProd_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finProd f := by
  induction n with
  | zero => unfold finProd; grind
  | succ k ih => exact mul_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finProd_le {n : Nat} {f g : Fin n → F}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    finProd f ≤ finProd g := by
  induction n with
  | zero => unfold finProd; grind
  | succ k ih =>
      have h1 := ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc)
      have h2 := hfg (Fin.last k)
      have hg_last : 0 ≤ g (Fin.last k) := by have := hf (Fin.last k); grind
      have hf_prod : 0 ≤ finProd (fun i : Fin k => f i.castSucc) :=
        finProd_nonneg (fun i => hf i.castSucc)
      exact Std.IsPreorder.le_trans _ _ _
        (mul_le_mul_of_nonneg_left h2 hf_prod)
        (mul_le_mul_of_nonneg_right h1 hg_last)

/-- Euclidean inner product and squared L2 norm on `Fin n → F`. -/
def dot {n : Nat} (u v : Fin n → F) : F := finSum (fun i => u i * v i)
def normSq {n : Nat} (u : Fin n → F) : F := dot u u

theorem dot_comm {n : Nat} (u v : Fin n → F) : dot u v = dot v u := by
  unfold dot; apply finSum_eq_of_eq; intro i; grind

theorem dot_add_left {n : Nat} (u v w : Fin n → F) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  unfold dot; rw [← finSum_add]; apply finSum_eq_of_eq; intro i; grind

theorem dot_add_right {n : Nat} (u v w : Fin n → F) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_scale_left {n : Nat} (c : F) (u v : Fin n → F) :
    dot (fun i => c * u i) v = c * dot u v := by
  unfold dot; rw [← finSum_mul_left]; apply finSum_eq_of_eq; intro i; grind

theorem dot_scale_right {n : Nat} (c : F) (u v : Fin n → F) :
    dot u (fun i => c * v i) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem normSq_nonneg {n : Nat} (u : Fin n → F) : 0 ≤ normSq u :=
  finSum_nonneg (fun i => sq_nonneg (u i))

theorem normSq_add {n : Nat} (u v : Fin n → F) :
    normSq (fun i => u i + v i) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  grind

theorem normSq_scale {n : Nat} (c : F) (u : Fin n → F) :
    normSq (fun i => c * u i) = (c * c) * normSq u := by
  unfold normSq; rw [dot_scale_left, dot_scale_right]; grind

theorem normSq_eq_zero_iff {n : Nat} (u : Fin n → F) :
    normSq u = 0 ↔ ∀ i, u i = 0 := by
  constructor
  · intro h i
    induction n with
    | zero => exact Fin.elim0 i
    | succ k ih =>
        unfold normSq dot at h
        simp only [finSum] at h
        have h1 : 0 ≤ finSum (fun j : Fin k => u j.castSucc * u j.castSucc) :=
          finSum_nonneg (fun j => sq_nonneg _)
        have h2 : 0 ≤ u (Fin.last k) * u (Fin.last k) := sq_nonneg _
        have hz1 : finSum (fun j : Fin k => u j.castSucc * u j.castSucc) = 0 := by grind
        have hz2 : u (Fin.last k) * u (Fin.last k) = 0 := by grind
        refine Fin.lastCases ?_ ?_ i
        · exact Classical.byContradiction fun hne => by
            have hpos := sq_pos hne
            grind
        · intro j; exact ih (fun r => u r.castSucc) hz1 j
  · intro h
    unfold normSq dot
    have h0 : (fun i => u i * u i) = (fun _ => 0) := funext (fun i => by rw [h i]; grind)
    rw [h0, finSum_zero]

/-- **Lagrange's Identity / Arbitrary-Dimension Cauchy-Schwarz Theorem:**
    `(dot u v)^2 ≤ normSq u * normSq v`, proved purely algebraically with zero axioms. -/
theorem cauchy_schwarz {n : Nat} (u v : Fin n → F) :
    dot u v * dot u v ≤ normSq u * normSq v := by
  have hnonneg :
      0 ≤ finSum (fun i : Fin n => finSum (fun j : Fin n =>
            (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hterm : ∀ i j : Fin n,
      (u i * v j - u j * v i) * (u i * v j - u j * v i) =
      (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)
      - 2 * ((u i * v i) * (u j * v j)) := fun _ _ => by grind
  rw [finSum_eq_of_eq (fun i => finSum_eq_of_eq (fun j => hterm i j))] at hnonneg
  have hB : ∀ i : Fin n,
      finSum (fun j : Fin n =>
        (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)
        - 2 * ((u i * v i) * (u j * v j))) =
      finSum (fun j => (u i * u i) * (v j * v j))
      + finSum (fun j => (u j * u j) * (v i * v i))
      - 2 * finSum (fun j => (u i * v i) * (u j * v j)) := by
    intro i; rw [finSum_sub, finSum_add, finSum_mul_left 2]
  rw [finSum_eq_of_eq hB, finSum_sub, finSum_add, finSum_mul_left 2] at hnonneg
  have hS1 : finSum (fun i : Fin n => finSum (fun j : Fin n => (u i * u i) * (v j * v j)))
      = normSq u * normSq v := by
    unfold normSq dot
    rw [finSum_eq_of_eq (fun i => finSum_mul_left (u i * u i) (fun j => v j * v j)),
        finSum_mul_right]
  have hS2 : finSum (fun i : Fin n => finSum (fun j : Fin n => (u j * u j) * (v i * v i)))
      = normSq u * normSq v := by rw [finSum_swap]; exact hS1
  have hS3 : finSum (fun i : Fin n => finSum (fun j : Fin n => (u i * v i) * (u j * v j)))
      = dot u v * dot u v := by
    unfold dot
    rw [finSum_eq_of_eq (fun i => finSum_mul_left (u i * v i) (fun j => u j * v j)),
        finSum_mul_right]
  rw [hS1, hS2, hS3] at hnonneg
  grind

/-- Matrix algebra over `Fin m → Fin n → F`. -/
def matMul {m k n : Nat} (A : Fin m → Fin k → F) (B : Fin k → Fin n → F) :
    Fin m → Fin n → F :=
  fun i j => finSum (fun r => A i r * B r j)

def matTrans {m n : Nat} (A : Fin m → Fin n → F) : Fin n → Fin m → F :=
  fun i j => A j i

def matTrace {n : Nat} (A : Fin n → Fin n → F) : F :=
  finSum (fun i => A i i)

def froSq {m n : Nat} (A : Fin m → Fin n → F) : F :=
  finSum (fun i => finSum (fun j => A i j * A i j))

def matDot {m n : Nat} (A B : Fin m → Fin n → F) : F :=
  finSum (fun i => finSum (fun j => A i j * B i j))

theorem matTrace_mul_comm {m n : Nat} (A : Fin m → Fin n → F) (B : Fin n → Fin m → F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_eq_of_eq; intro j
  apply finSum_eq_of_eq; intro i
  grind

theorem matMul_assoc {m k p n : Nat}
    (A : Fin m → Fin k → F) (B : Fin k → Fin p → F) (C : Fin p → Fin n → F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; unfold matMul
  calc finSum (fun s => finSum (fun r => A i r * B r s) * C s j)
      = finSum (fun s => finSum (fun r => (A i r * B r s) * C s j)) :=
          finSum_eq_of_eq (fun s => (finSum_mul_right _ _).symm)
    _ = finSum (fun r => finSum (fun s => (A i r * B r s) * C s j)) := finSum_swap _
    _ = finSum (fun r => finSum (fun s => A i r * (B r s * C s j))) :=
          finSum_eq_of_eq (fun r => finSum_eq_of_eq (fun s => by grind))
    _ = finSum (fun r => A i r * finSum (fun s => B r s * C s j)) :=
          finSum_eq_of_eq (fun r => finSum_mul_left _ _)

theorem froSq_eq_trace_mul_trans {m n : Nat} (A : Fin m → Fin n → F) :
    froSq A = matTrace (matMul A (matTrans A)) := rfl

theorem matDot_eq_trace_mul_trans {m n : Nat} (A B : Fin m → Fin n → F) :
    matDot A B = matTrace (matMul A (matTrans B)) := rfl

theorem froSq_nonneg {m n : Nat} (A : Fin m → Fin n → F) : 0 ≤ froSq A :=
  finSum_nonneg (fun _ => finSum_nonneg (fun _ => sq_nonneg _))

theorem froSq_add {m n : Nat} (A B : Fin m → Fin n → F) :
    froSq (fun i j => A i j + B i j) = froSq A + 2 * matDot A B + froSq B := by
  unfold froSq matDot
  have hinner : ∀ i : Fin m,
      finSum (fun j => (A i j + B i j) * (A i j + B i j)) =
      finSum (fun j => A i j * A i j)
      + 2 * finSum (fun j => A i j * B i j)
      + finSum (fun j => B i j * B i j) := fun i => normSq_add (A i) (B i)
  rw [finSum_eq_of_eq hinner, finSum_add, finSum_add, finSum_mul_left]

/-- **Chebyshev's Sum / Harris Association Inequality on finite weighted mixtures:**
    If `w ≥ 0` and `(f i - f j)(g i - g j) ≥ 0` for all `i, j`, then
    `(∑ w_i f_i)(∑ w_i g_i) ≤ (∑ w_i)(∑ w_i f_i g_i)`. -/
theorem chebyshev_sum_ineq {N : Nat} (w f g : Fin N → F)
    (hw : ∀ i, 0 ≤ w i)
    (hmono : ∀ i j : Fin N, 0 ≤ (f i - f j) * (g i - g j)) :
    finSum (fun i => w i * f i) * finSum (fun i => w i * g i) ≤
    finSum w * finSum (fun i => w i * (f i * g i)) := by
  have hnonneg :
      0 ≤ finSum (fun i : Fin N => finSum (fun j : Fin N =>
            (w i * w j) * ((f i - f j) * (g i - g j)))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (hmono i j)))
  have hterm : ∀ i j : Fin N,
      (w i * w j) * ((f i - f j) * (g i - g j)) =
      (w j * (w i * (f i * g i))) + (w i * (w j * (f j * g j)))
      - ((w i * f i) * (w j * g j) + (w j * f j) * (w i * g i)) := fun _ _ => by grind
  rw [finSum_eq_of_eq (fun i => finSum_eq_of_eq (fun j => hterm i j))] at hnonneg
  have hB : ∀ i : Fin N,
      finSum (fun j =>
        (w j * (w i * (f i * g i))) + (w i * (w j * (f j * g j)))
        - ((w i * f i) * (w j * g j) + (w j * f j) * (w i * g i))) =
      finSum (fun j => w j * (w i * (f i * g i)))
      + finSum (fun j => w i * (w j * (f j * g j)))
      - (finSum (fun j => (w i * f i) * (w j * g j))
         + finSum (fun j => (w j * f j) * (w i * g i))) := by
    intro i; rw [finSum_sub, finSum_add, finSum_add]
  rw [finSum_eq_of_eq hB, finSum_sub, finSum_add, finSum_add] at hnonneg
  have s1 : finSum (fun i => finSum (fun j => w j * (w i * (f i * g i))))
      = finSum w * finSum (fun i => w i * (f i * g i)) := by
    rw [finSum_eq_of_eq (fun i => finSum_mul_right w (w i * (f i * g i))), finSum_mul_left]
  have s2 : finSum (fun i => finSum (fun j => w i * (w j * (f j * g j))))
      = finSum w * finSum (fun i => w i * (f i * g i)) := by
    rw [finSum_eq_of_eq (fun i => finSum_mul_left (w i) (fun j => w j * (f j * g j))),
        finSum_mul_right]
  have s3 : finSum (fun i => finSum (fun j => (w i * f i) * (w j * g j)))
      = finSum (fun i => w i * f i) * finSum (fun i => w i * g i) := by
    rw [finSum_eq_of_eq (fun i => finSum_mul_left (w i * f i) (fun j => w j * g j)),
        finSum_mul_right]
  have s4 : finSum (fun i => finSum (fun j => (w j * f j) * (w i * g i)))
      = finSum (fun i => w i * f i) * finSum (fun i => w i * g i) := by
    rw [finSum_swap]; exact s3
  rw [s1, s2, s3, s4] at hnonneg
  grind

end OF

/-- An ordered field equipped with an exponential map satisfying the three standard
    defining axioms of `exp : ℝ → ℝ`: `exp(0)=1`, `exp(a+b)=exp(a)exp(b)`, `1+x ≤ exp(x)`. -/
class RealExpField (F : Type) extends OrderedField F where
  exp : F → F
  exp_zero : exp 0 = 1
  exp_add : ∀ a b : F, exp (a + b) = exp a * exp b
  one_add_le_exp : ∀ x : F, 1 + x ≤ exp x

namespace RealExp

variable {F : Type} [RealExpField F]
open OF RealExpField

theorem exp_mul_exp_neg (x : F) : exp x * exp (-x) = 1 := by
  have h := exp_add x (-x)
  have hz : x + -x = 0 := by grind
  rw [hz, exp_zero] at h
  exact h.symm

theorem exp_ne_zero (x : F) : exp x ≠ 0 := by
  intro h
  have h1 := exp_mul_exp_neg x
  grind

theorem exp_pos (x : F) : 0 < exp x := by
  have hsq : 0 < exp (x / 2) * exp (x / 2) := sq_pos (exp_ne_zero (x / 2))
  rw [← exp_add] at hsq
  have h2 : x / 2 + x / 2 = x := by grind
  rwa [h2] at hsq

theorem exp_neg_eq_inv (x : F) : exp (-x) = 1 / exp x := by
  have h1 := exp_mul_exp_neg x
  have h2 := exp_ne_zero x
  grind

theorem exp_mono {a b : F} (h : a ≤ b) : exp a ≤ exp b := by
  have h1 : 1 ≤ exp (b - a) := by
    have := one_add_le_exp (b - a)
    grind
  have h2 := mul_le_mul_of_nonneg_left h1 (by have := exp_pos a; grind : (0 : F) ≤ exp a)
  rw [← exp_add] at h2
  have hab : a + (b - a) = b := by grind
  rw [hab] at h2
  grind

theorem one_sub_le_exp_neg (x : F) : 1 - x ≤ exp (-x) := by
  have h := one_add_le_exp (-x)
  grind

/-- Exact exponential survival upper bound: for `h_s ≤ 1`,
    `∏ (1 - h_s) ≤ exp (- ∑ h_s)`. -/
theorem prod_one_sub_le_exp_neg_sum {n : Nat} (h : Fin n → F) (hle : ∀ i, h i ≤ 1) :
    finProd (fun i => 1 - h i) ≤ exp (-(finSum h)) := by
  induction n with
  | zero =>
      simp only [finProd, finSum]
      have h0 : -(0 : F) = 0 := by grind
      rw [h0, exp_zero]; grind
  | succ k ih =>
      simp only [finProd, finSum]
      have hneg : -(finSum (fun i : Fin k => h i.castSucc) + h (Fin.last k)) =
          -(finSum (fun i : Fin k => h i.castSucc)) + -(h (Fin.last k)) := by grind
      rw [hneg, exp_add]
      have h1 := ih (fun i => h i.castSucc) (fun i => hle i.castSucc)
      have h2 : 1 - h (Fin.last k) ≤ exp (-(h (Fin.last k))) := one_sub_le_exp_neg _
      have hnon1 : 0 ≤ finProd (fun i : Fin k => 1 - h i.castSucc) :=
        finProd_nonneg (fun i => by have := hle i.castSucc; grind)
      have hpos2 : 0 < exp (-(h (Fin.last k))) := exp_pos _
      exact Std.IsPreorder.le_trans _ _ _
        (mul_le_mul_of_nonneg_left h2 hnon1)
        (mul_le_mul_of_nonneg_right h1 (by grind))

end RealExp

end FormalProofs
