import FormalProofs.Common

/-!
Finite algebra for the mapping paper. The probability kernels and analytic
properties of entropy are arguments. The results below do not require a
particular construction of the real numbers, the logarithm or exponentiation.
-/
namespace FormalProofs.Mapping
open OF
variable {F : Type} [OrderedField F]

/-- The four counts sum to n because each hit has exactly one label. -/
theorem coverage_identity (a b c d n : Nat) (partition : n = a + b + c + d) :
    (5 ≤ n ∧ 2 ≤ max (max a b) (max c d)) ↔ 5 ≤ n := by
  omega

/-- A finite probability mass function, including nonnegativity. -/
def Distribution {k : Nat} (p : Fin k → F) : Prop :=
  (∀ i, 0 ≤ p i) ∧ finSum p = 1

/-- Every positive-mass child has a selected parent of conditional mass one. -/
def Deterministic {n k : Nat} (w : Fin n → F) (q : Fin n → Fin k → F) : Prop :=
  ∃ parent : Fin n → Fin k, ∀ i, 0 < w i → q i (parent i) = 1

def conditional {n k : Nat} (w : Fin n → F) (q : Fin n → Fin k → F)
    (H : (Fin k → F) → F) : F :=
  finSum (fun i => w i * H (q i))

/-- Assume nonnegative row entropy vanishing precisely on point masses,
and an exponential on nonnegative values that takes the value one only at zero.
The weighted sum then detects almost-sure functional dependence. -/
theorem deterministic_ancestry {n k : Nat} (w : Fin n → F) (q : Fin n → Fin k → F)
    (hw : Distribution w) (hq : ∀ i, Distribution (q i))
    (H : (Fin k → F) → F) (expTwo : F → F)
    (hH : ∀ p, Distribution p → 0 ≤ H p ∧ (H p = 0 ↔ ∃ j, p j = 1))
    (hexp : ∀ t, 0 ≤ t → (expTwo t = 1 ↔ t = 0)) :
    expTwo (conditional w q H) = 1 ↔ Deterministic w q := by
  have hn : ∀ i, 0 ≤ w i * H (q i) := fun i =>
    mul_nonneg (hw.1 i) (hH (q i) (hq i)).1
  have hsum : 0 ≤ conditional w q H := finSum_nonneg hn
  rw [hexp _ hsum]
  constructor
  · intro hz
    have each (i : Fin n) : ∃ j : Fin k, 0 < w i → q i j = 1 := by
      by_cases hp : 0 < w i
      · have hb : w i * H (q i) ≤ 0 := by
          rw [← hz]
          exact single_le_finSum hn i
        have he : H (q i) = 0 := by
          have he0 := (hH (q i) (hq i)).1
          by_cases zero : H (q i) = 0
          · exact zero
          · have pos := mul_pos hp (show 0 < H (q i) from by grind)
            grind
        obtain ⟨j, hj⟩ := (hH (q i) (hq i)).2.mp he
        exact ⟨j, fun _ => hj⟩
      · cases k with
        | zero =>
          have eq : (0 : F) = 1 := (hq i).2
          grind
        | succ t => exact ⟨⟨0, Nat.zero_lt_succ t⟩, fun h => False.elim (hp h)⟩
    exact ⟨fun i => Classical.choose (each i), fun i => Classical.choose_spec (each i)⟩
  · rintro ⟨parent, h⟩
    have heach : ∀ i, w i * H (q i) = 0 := by
      intro i
      by_cases hp : 0 < w i
      · have hz := (hH (q i) (hq i)).2.mpr ⟨parent i, h i hp⟩
        grind
      · have hw0 := hw.1 i
        have : w i = 0 := by grind
        grind
    unfold conditional
    rw [finSum_eq_of_eq heach, finSum_zero]

/-- Entropy of the product kernel w_i q_ij. It suffices to supply the
pointwise product identity for eta(x) = -x log_2 x, including eta(0)=0. -/
theorem chain_rule {n k : Nat} (w : Fin n → F) (q : Fin n → Fin k → F)
    (eta : F → F) (hmass : ∀ i, finSum (q i) = 1)
    (hprod : ∀ i j, eta (w i * q i j) = eta (w i) * q i j + w i * eta (q i j)) :
    finSum (fun i => finSum (fun j => eta (w i * q i j))) =
      finSum (fun i => eta (w i)) + conditional w q (fun p => finSum (fun j => eta (p j))) := by
  unfold conditional
  rw [← finSum_add]
  apply finSum_eq_of_eq
  intro i
  rw [finSum_eq_of_eq (hprod i), finSum_add, finSum_mul_left, finSum_mul_left, hmass]
  grind

/-- Two normalized conditional kernels factorize the same finite joint law. -/
theorem entropy_difference {n k : Nat} (c : Fin n → F) (p : Fin k → F)
    (pc : Fin n → Fin k → F) (cp : Fin k → Fin n → F)
    (eta : F → F) (hpc : ∀ i, Distribution (pc i)) (hcp : ∀ j, Distribution (cp j))
    (joint : ∀ i j, c i * pc i j = p j * cp j i)
    (h1 : ∀ i j, eta (c i * pc i j) = eta (c i) * pc i j + c i * eta (pc i j))
    (h2 : ∀ j i, eta (p j * cp j i) = eta (p j) * cp j i + p j * eta (cp j i)) :
    conditional c pc (fun row => finSum (fun j => eta (row j))) -
    conditional p cp (fun row => finSum (fun i => eta (row i))) =
    finSum (fun j => eta (p j)) - finSum (fun i => eta (c i)) := by
  have h := chain_rule c pc eta (fun i => (hpc i).2) h1
  have other := chain_rule p cp eta (fun j => (hcp j).2) h2
  rw [finSum_swap] at h
  have same : (fun j => finSum (fun i => eta (c i * pc i j))) =
              (fun j => finSum (fun i => eta (p j * cp j i))) := by
    funext j
    exact finSum_eq_of_eq (fun i => congrArg eta (joint i j))
  rw [same, other] at h
  grind

/-- The saving is a difference of costs. -/
theorem cost_boundary (L D : F) :
    L*D - (2*L+D) = (L-1)*(D-2)-2 ∧
    (2*L+D < L*D ↔ 2 < (L-1)*(D-2)) ∧
    (2*L+D = L*D ↔ 2 = (L-1)*(D-2)) := by
  have h : L*D - (2*L+D) = (L-1)*(D-2)-2 := by grind
  grind

/-- The ratio lies strictly between 12.64 and 12.65. -/
theorem cost_example :
    (18 * 85 - (2 * 18 + 85) : Nat) = 1409 ∧
    ((18 * 85 : Rat) / (2 * 18 + 85)) = 1530 / 121 ∧
    (1264 : Rat) / 100 < 1530 / 121 ∧ (1530 : Rat) / 121 < 1265 / 100 := by
  constructor
  · rfl
  · grind

/-- Restrict a finite sum to the observations with positive energy. -/
noncomputable def positiveSum {n : Nat} (e x : Fin n → F) : F :=
  open Classical in finSum (fun i => if 0 < e i then x i else 0)

theorem delivered_dose {n : Nat} (d e : Fin n → F) (hn : 0 < n)
    (he : ∀ i, 0 ≤ e i) (hz : ∀ i, e i = 0 → d i = 0) (htotal : 0 < finSum e) :
    finSum d / (Nat.cast n : F) =
      (finSum e / (Nat.cast n : F)) * (positiveSum e d / positiveSum e e) := by
  classical
  have keep (x : Fin n → F) (h : ∀ i, e i = 0 → x i = 0) :
      positiveSum e x = finSum x := by
    unfold positiveSum
    apply finSum_eq_of_eq
    intro i
    split
    · rfl
    · have hnn := he i
      exact (h i (by grind)).symm
  rw [keep d hz, keep e (fun _ h => h)]
  have hpos := natCast_pos (F := F) hn
  have hne : finSum e ≠ 0 := by grind
  grind

end FormalProofs.Mapping
