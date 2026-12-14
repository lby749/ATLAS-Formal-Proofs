import FormalProofs.Common

/-!
Finite-dimensional control identities. All operations are over an ordered
field. Norms that appear unsquared are supplied as nonnegative witnesses
with the specified square. The proofs do not assume an implementation of
floating-point arithmetic, an SVD algorithm, or any model-specific data.
-/
namespace Control
open FormalProofs OF

variable {F : Type} [OrderedField F] {n m r : Nat}

/-- The scalar product against a linear combination of rows. -/
theorem dot_combination (rows : Fin m → Fin n → F) (c : Fin m → F) (v : Fin n → F) :
    dot (fun j => finSum (fun i => c i * rows i j)) v =
    finSum (fun i => c i * dot (rows i) v) := by
  unfold dot
  simp only [← finSum_mul_right, ← finSum_mul_left]
  rw [finSum_swap]
  apply finSum_eq_of_eq
  intro i
  apply finSum_eq_of_eq
  intro j
  grind

/-- Orthonormal columns are represented by their transposes, one per row. -/
def Orthonormal (u : Fin r → Fin n → F) : Prop :=
  ∀ i j, dot (u i) (u j) = if i = j then 1 else 0

def filtered (u : Fin r → Fin n → F) (a : F) (x : Fin n → F) : Fin n → F :=
  fun j => x j + (-a) * finSum (fun i => dot x (u i) * u i j)

private theorem select_one (j : Fin r) (c : F) :
    finSum (fun i => if i = j then c else 0) = c := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold finSum
    refine Fin.lastCases ?_ ?_ j
    · have hh : ∀ i : Fin k, (if i.castSucc = Fin.last k then c else 0) = 0 := by
        intro i
        have h : i.castSucc ≠ Fin.last k := by
          intro e
          have lt := Fin.castSucc_lt_last i
          rw [e] at lt
          exact Nat.lt_irrefl _ lt
        simp [h]
      rw [finSum_eq_of_eq hh, finSum_zero]
      simp only [ite_true]
      grind
    · intro a
      have h : Fin.last k ≠ a.castSucc := by
        intro e
        have lt := Fin.castSucc_lt_last a
        rw [← e] at lt
        exact Nat.lt_irrefl _ lt
      simp only [Fin.castSucc_inj, ite_eq_right h, ih]
      grind

/-- The component on each selected column is scaled by exactly 1-a. -/
theorem filter_component (u : Fin r → Fin n → F) (hu : Orthonormal u)
    (a : F) (x : Fin n → F) (j : Fin r) :
    dot (filtered u a x) (u j) = (1-a) * dot x (u j) := by
  unfold filtered
  rw [dot_add_left, dot_scale_left, dot_combination]
  have h : ∀ i, dot x (u i) * dot (u i) (u j) =
      if i = j then dot x (u j) else 0 := by
    intro i
    rw [hu i j]
    split <;> grind
  rw [finSum_eq_of_eq h, select_one]
  grind

/-- A protected vector is fixed pointwise. -/
theorem filter_fixes (u : Fin r → Fin n → F) (a : F) (q : Fin n → F)
    (h : ∀ i, dot q (u i) = 0) : filtered u a q = q := by
  funext j
  unfold filtered
  have hz : ∀ i, dot q (u i) * u i j = 0 := by intro i; rw [h]; grind
  rw [finSum_eq_of_eq hz, finSum_zero]
  grind

/-- A protected readout of any state remains unchanged. -/
theorem protected_readout (u : Fin r → Fin n → F) (a : F) (q x : Fin n → F)
    (h : ∀ i, dot q (u i) = 0) : dot q (filtered u a x) = dot q x := by
  rw [dot_comm, dot_comm q x]
  unfold filtered
  rw [dot_add_left, dot_scale_left, dot_combination]
  have hz : ∀ i, dot x (u i) * dot (u i) q = 0 := by
    intro i
    rw [dot_comm (u i) q, h]
    grind
  rw [finSum_eq_of_eq hz, finSum_zero]
  grind

/-- The same protected readout survives any finite sequence of gains. -/
theorem repeated_protection (u : Fin r → Fin n → F) (q x : Fin n → F)
    (h : ∀ i, dot q (u i) = 0) (gains : List F) :
    dot q (gains.foldl (fun y a => filtered u a y) x) = dot q x := by
  induction gains generalizing x with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih, protected_readout u a q x h]

/-- An arbitrary intervening map cannot undo the final orthogonal projection.
The readout may be any linear combination in the protected span. -/
theorem bilateral_projection (q : Fin r → Fin n → F) (hq : Orthonormal q)
    (B : (Fin n → F) → (Fin n → F)) (v : Fin n → F) (c : Fin r → F) :
    dot (fun j => finSum (fun i => c i * q i j))
        (filtered q 1 (B (filtered q 1 v))) = 0 := by
  rw [dot_combination]
  have ht : ∀ i, c i * dot (q i) (filtered q 1 (B (filtered q 1 v))) = 0 := by
    intro i
    rw [dot_comm, filter_component q hq]
    grind
  rw [finSum_eq_of_eq ht, finSum_zero]

/-- Sum of values on the positive-dose support. -/
noncomputable def onPositive (e x : Fin n → F) : F :=
  open Classical in finSum (fun i => if 0 < e i then x i else 0)

theorem delivered_dose (e d : Fin n → F) (hn : 0 < n)
    (he : ∀ i, 0 ≤ e i) (hd : ∀ i, e i = 0 → d i = 0)
    (hs : 0 < finSum e) :
    finSum d / (Nat.cast n : F) =
      (finSum e / (Nat.cast n : F)) * (onPositive e d / onPositive e e) := by
  classical
  have keep (x : Fin n → F) (hx : ∀ i, e i = 0 → x i = 0) :
      onPositive e x = finSum x := by
    unfold onPositive
    apply finSum_eq_of_eq
    intro i
    split
    · rfl
    · have := he i
      exact (hx i (by grind)).symm
  rw [keep d hd, keep e (fun _ h => h)]
  have en : finSum e ≠ 0 := by grind
  have hp : (0 : F) < Nat.cast n := natCast_pos hn
  have nn : (Nat.cast n : F) ≠ 0 := by grind
  grind


theorem directional_contribution (a : F) (w v : Fin n → F) (L H : F)
    (hL : 0 ≤ L) (hSq : normSq w = L*L) (hU : normSq v = 1) (hH : 0 < H) :
    absVal (a * dot w v) / H ≤ absVal a * L / H := by
  have h := cauchy_schwarz w v
  rw [hSq,hU] at h
  have hh := abs_le_of_sq_le hL (show dot w v * dot w v ≤ L*L by grind)
  rw [abs_mul]
  exact div_le_div_of_pos_right (mul_le_mul_of_nonneg_left hh (abs_nonneg a)) hH

private theorem abs_sum (x : Fin r → F) :
    absVal (finSum x) ≤ finSum (fun i => absVal (x i)) := by
  induction r with
  | zero => unfold finSum; rw [abs_of_nonneg (by grind : (0:F) ≤ 0)]; grind
  | succ k ih =>
    unfold finSum
    have hp := ih (fun i => x i.castSucc)
    have ht := abs_add_le (finSum (fun i : Fin k => x i.castSucc)) (x (Fin.last k))
    grind

theorem combined_contribution (a L : Fin r → F) (w : Fin r → Fin n → F)
    (v : Fin n → F) (H : F) (hL : ∀ i, 0 ≤ L i)
    (hSq : ∀ i, normSq (w i) = L i * L i) (hU : normSq v = 1) (hH : 0 < H) :
    absVal (finSum (fun i => a i * dot (w i) v)) / H ≤
      finSum (fun i => absVal (a i) * L i / H) := by
  have hp := div_le_div_of_pos_right (abs_sum (fun i => a i * dot (w i) v)) hH
  have hs : finSum (fun i => absVal (a i * dot (w i) v)) / H =
      finSum (fun i => absVal (a i * dot (w i) v) / H) := by
    have hh : ∀ x : F, x / H = x * (1 / H) := by intro x; grind
    rw [hh, ← finSum_mul_right]
    apply finSum_eq_of_eq
    intro i
    exact (hh _).symm
  rw [hs] at hp
  have hq := finSum_le (fun i => directional_contribution (a i) (w i) v (L i) H (hL i) (hSq i) hU hH)
  grind

/-- Equality need not hold when contributions cancel. -/
theorem opposing_contributions (F : Type) [OrderedField F] :
    absVal ((1 : F) + (-1)) < absVal (1 : F) + absVal (-1 : F) := by
  rw [abs_of_nonneg (by grind : (0:F) ≤ 1 + -1), abs_of_nonneg (by grind : (0:F) ≤ 1),
      abs_of_neg (by grind : (-1:F) < 0)]
  grind

/-- Index by the positive spectral shares, one entry per nonzero mode. -/
theorem participation (q : Fin r → F) (hpos : ∀ i, 0 < q i) (hs : finSum q = 1)
    (hr : 0 < r) :
    1 ≤ 1 / normSq q ∧ 1 / normSq q ≤ Nat.cast r ∧
    (1 / normSq q = 1 ↔ r = 1) := by
  have hnn : ∀ i, 0 ≤ q i := by intro i; have := hpos i; grind
  have hc := cauchy_schwarz q (fun _ => 1)
  have hu : dot q (fun _ => 1) = 1 := by
    unfold dot
    rw [← hs]
    apply finSum_eq_of_eq
    intro i
    grind
  have hu2 : normSq (fun _ : Fin r => (1:F)) = Nat.cast r := by
    unfold normSq dot
    have hh : ∀ _ : Fin r, (1:F) * 1 = 1 := by intro; grind
    rw [finSum_eq_of_eq hh, finSum_const]
    grind
  rw [hu,hu2] at hc
  have h2 : 0 < normSq q := by
    have ha := normSq_nonneg q
    have hb : normSq q ≠ 0 := by intro e; rw [e] at hc; grind
    grind
  have bd : ∀ i, q i ≤ 1 := by intro i; rw [← hs]; exact single_le_finSum hnn i
  have gap : ∀ i, 0 ≤ q i - q i * q i := by
    intro i
    have := mul_le_mul_of_nonneg_left (bd i) (hnn i)
    grind
  have lo : 1 ≤ 1 / normSq q := by
    have hg := finSum_nonneg gap
    rw [finSum_sub,hs] at hg
    change 0 ≤ 1 - normSq q at hg
    exact (le_div_iff h2).mpr (by grind)
  have hi : 1 / normSq q ≤ Nat.cast r := (div_le_iff h2).mpr (by grind)
  refine ⟨lo,hi,?_⟩
  constructor
  · intro he
    have hx : normSq q ≤ 1 := by have := (le_div_iff h2).mp lo; grind
    have hy : 1 ≤ normSq q := by
      have := (div_le_iff h2).mp (show 1 / normSq q ≤ 1 by rw [he]; grind)
      grind
    have ht : ∀ i, q i = 1 := by
      intro i
      have hi' := single_le_finSum gap i
      rw [finSum_sub,hs] at hi'
      change q i - q i * q i ≤ 1 - normSq q at hi'
      have hz := hpos i
      have hu' := bd i
      apply Classical.byContradiction
      intro h
      have ha := mul_lt_mul_of_pos_left (show q i < 1 by grind) hz
      grind
    rw [finSum_eq_of_eq ht, finSum_const] at hs
    have hs' : (Nat.cast r : F) = 1 := by grind
    cases r with
    | zero => omega
    | succ k =>
      by_cases h : k = 0
      · omega
      · have hk : (0:F) < Nat.cast k := natCast_pos (by omega)
        have hh : (Nat.cast (k+1) : F) = Nat.cast k + 1 := by grind
        grind
  · intro h
    subst r
    grind


/-- Matrix rows and the pullback of a readout. -/
def linearMap (A : Fin m → Fin n → F) (x : Fin n → F) : Fin m → F :=
  fun i => dot (A i) x

def adjointReadout (A : Fin m → Fin n → F) (q : Fin m → F) : Fin n → F :=
  fun j => finSum (fun i => q i * A i j)

theorem readout_identity (A : Fin m → Fin n → F) (q : Fin m → F) (x : Fin n → F) :
    dot q (linearMap A x) = dot (adjointReadout A q) x := by
  exact (dot_combination A q x).symm

/-- A constructive minimizer on the closed ball. -/
theorem ball_minimum (v : Fin n → F) (R L : F)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hs : normSq v = L*L) :
    (∀ x, normSq x ≤ R*R → -(R*L) ≤ dot v x) ∧
    (∃ x, normSq x ≤ R*R ∧ dot v x = -(R*L)) := by
  constructor
  · intro x hx
    have h := cauchy_schwarz v x
    rw [hs] at h
    have h' := mul_le_mul_of_nonneg_left hx (sq_nonneg L)
    have hg : dot v x * dot v x ≤ (R*L)*(R*L) := by grind
    have hb := abs_le_of_sq_le (mul_nonneg hR hL) hg
    have hn := neg_le_abs (dot v x)
    grind
  · by_cases hz : L = 0
    · refine ⟨v, ?_, ?_⟩
      · have := sq_nonneg R
        grind
      · change normSq v = _
        grind
    · refine ⟨fun j => (-R/L) * v j, ?_, ?_⟩
      · rw [normSq_scale,hs]
        have h : (-R / L) * L = -R := by grind
        have he : (-R / L * (-R / L)) * (L * L) = (-R/L * L) * (-R/L * L) := by grind
        rw [he, h]
        grind
      · rw [dot_scale_right]
        change (-R/L) * normSq v = _
        rw [hs]
        grind

/-- Strict positivity for every perturbation iff the attained margin is positive. -/
theorem bounded_drift_iff (A : Fin m → Fin n → F) (q : Fin m → F) (M R L : F)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hs : normSq (adjointReadout A q) = L*L) :
    (∀ x, normSq x ≤ R*R → 0 < M + dot q (linearMap A x)) ↔ R*L < M := by
  obtain ⟨bound, x0, hx0, eq⟩ := ball_minimum (adjointReadout A q) R L hR hL hs
  constructor
  · intro pos
    have h := pos x0 hx0
    rw [readout_identity, eq] at h
    grind
  · intro hm x hx
    have h := bound x hx
    rw [readout_identity]
    grind

/-- A strict product cutoff makes every component of a scaled write zero. -/
theorem deadzone_write (x : Fin n → F) (g h t c : F)
    (hlt : g*h < t) :
    (open Classical in
       fun i => (if t ≤ g*h then (if g*h / c ≤ 1 then g*h / c else 1) else 0) * x i)
    = (fun _ => 0) := by
  classical
  funext i
  have hx : ¬ t ≤ g*h := by grind
  simp only [ite_eq_right hx]
  grind

/-- Total and separate cancellation factors for arbitrary signs. -/
theorem cancellation_identity (A S I : F)
    (hA : A ≠ 0) (hS : S ≠ 0) (hT : S + I ≠ 0) :
    (A / absVal (S+I)) / (A / absVal S) = 1 / absVal (1 + I/S) := by
  have s := abs_pos hS
  have t := abs_pos hT
  have fac : (1 + I/S)*S = S+I := by grind
  have h : absVal (1 + I/S)*absVal S = absVal (S+I) := by
    rw [← abs_mul, fac]
  have sn : absVal S ≠ 0 := by grind
  have tn : absVal (S+I) ≠ 0 := by grind
  have cn : absVal (1 + I/S) ≠ 0 := by
    intro hz
    rw [hz] at h
    grind
  have an : A / absVal S ≠ 0 := by
    have eq : A / absVal S * absVal S = A := by grind
    intro hz
    rw [hz] at eq
    grind
  grind

end Control
