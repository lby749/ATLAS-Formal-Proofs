import FormalProofs.Common

namespace FormalProofs.V12_4

open FormalProofs
open FormalProofs.OF
open FormalProofs.RealExp

/- ============================================================================
   HELPER LEMMAS FOR FINITE INDEX SPLITTING & FIELD FRACTION CANCELLATION
   ============================================================================ -/

section Helpers

variable {F : Type} [OrderedField F]

theorem mul_div_mul_cancel_right {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  have hbc : b * c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x * (1 / c)) h0
    have h2 : b * c * (1 / c) = b := by grind
    grind
  have h1 : ((a * c) / (b * c)) * (b * c) = a * c := by grind
  have h2 : (a / b) * (b * c) = a * c := by
    have : (a / b) * b = a := by grind
    grind
  have hdiff : ((a * c) / (b * c) - a / b) * (b * c) = 0 := by grind
  have h3 := congrArg (fun x => x * (1 / (b * c))) hdiff
  have h4 : ((a * c) / (b * c) - a / b) * (b * c) * (1 / (b * c)) = (a * c) / (b * c) - a / b := by grind
  grind

theorem mul_div_mul_cancel_left {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b := by
  have h1 : c * a = a * c := by grind
  have h2 : c * b = b * c := by grind
  rw [h1, h2]
  exact mul_div_mul_cancel_right hb hc

theorem finSum_ite_eq {n : Nat} (c : Fin n) (a : F) :
    finSum (fun j : Fin n => if j = c then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ k ih =>
      unfold finSum
      refine Fin.lastCases ?_ ?_ c
      · have h0 : (fun i : Fin k => if i.castSucc = Fin.last k then a else (0 : F)) =
            (fun _ => 0) := by
          funext i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
        rw [h0, finSum_zero]
        simp
        grind
      · intro i
        have hlast : ¬ (Fin.last k = i.castSucc) := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castSucc, Fin.last] at hv
          omega
        simp only [hlast, ↓reduceIte]
        have hcast : (fun j : Fin k => if j.castSucc = i.castSucc then a else (0 : F)) =
            (fun j : Fin k => if j = i then a else 0) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · have hne : j.castSucc ≠ i.castSucc := by
              intro h
              apply hji
              apply Fin.ext
              have hv := congrArg Fin.val h
              simpa [Fin.castSucc] using hv
            simp [hji, hne]
        rw [hcast, ih i]
        grind

theorem finSum_split_at {n : Nat} (f : Fin n → F) (c : Fin n) :
    finSum f = f c + finSum (fun j : Fin n => if j = c then 0 else f j) := by
  have hdecomp : finSum f =
      finSum (fun j : Fin n => (if j = c then f c else 0) + (if j = c then 0 else f j)) := by
    apply finSum_eq_of_eq
    intro j
    by_cases hj : j = c
    · subst hj; simp; grind
    · simp [hj]; grind
  rw [hdecomp, finSum_add, finSum_ite_eq]

theorem finSum_const_except {n : Nat} (c : Fin n) (b : F) :
    finSum (fun j : Fin n => if j = c then (0 : F) else b) = (Nat.cast n - 1) * b := by
  have h := finSum_split_at (fun _ : Fin n => b) c
  rw [finSum_const] at h
  grind

theorem dot_finSum_left {m d : Nat} (u : Fin m → Fin d → F) (v : Fin d → F) :
    dot (fun k => finSum (fun i : Fin m => u i k)) v = finSum (fun i : Fin m => dot (u i) v) := by
  unfold dot
  have h1 : finSum (fun k : Fin d => finSum (fun i : Fin m => u i k) * v k) =
      finSum (fun k : Fin d => finSum (fun i : Fin m => u i k * v k)) := by
    apply finSum_eq_of_eq
    intro k
    rw [← finSum_mul_right]
  rw [h1, finSum_swap]

end Helpers

/- ============================================================================
   THEOREM 1 (T1): SPHERICAL DRIFT-DIFFUSION PARTICIPATION RATIO &
                   THREE-REGIME COT GEOMETRIC SEPARATION
   ============================================================================ -/

section Theorem1

variable {F : Type} [OrderedField F]

/-- Closed-form participation ratio of an `r`-dimensional covariance spectrum with
    one drift-amplified axis `lambda_1 = sigma^2 + alpha` and `r - 1` isotropic
    diffusion axes `lambda_2 = ... = lambda_r = sigma^2`. -/
def dprSpectrum (r s2 alpha : F) : F :=
  ((r * s2 + alpha) * (r * s2 + alpha)) / ((r - 1) * (s2 * s2) + (s2 + alpha) * (s2 + alpha))

/-- Dimensionless participation ratio as a function of active rank `r` and Péclet number `Pe = alpha / s2`. -/
def dprPeclet (r pe : F) : F :=
  ((r + pe) * (r + pe)) / (r + 2 * pe + pe * pe)

/-- T1a: Exact scale invariance: `dprSpectrum(r, s2, alpha)` depends ONLY on `(r, Pe = alpha / s2)`. -/
theorem t1a_dpr_scale_invariant {r s2 alpha : F}
    (hr : 1 < r) (hs2 : 0 < s2) (ha : 0 ≤ alpha) :
    dprSpectrum r s2 alpha = dprPeclet r (alpha / s2) := by
  unfold dprSpectrum dprPeclet
  have hs2_ne : s2 ≠ 0 := by grind
  have hpe_nn : 0 ≤ alpha / s2 := div_nonneg ha hs2
  have hpe_sq : 0 ≤ (alpha / s2) * (alpha / s2) := sq_nonneg (alpha / s2)
  have hden2_pos : 0 < r + 2 * (alpha / s2) + (alpha / s2) * (alpha / s2) := by grind
  have hden2_ne : r + 2 * (alpha / s2) + (alpha / s2) * (alpha / s2) ≠ 0 := by grind
  have hs2_sq_pos : 0 < s2 * s2 := mul_pos hs2 hs2
  have hs2_sq_ne : s2 * s2 ≠ 0 := by grind
  have hden1_eq : (r - 1) * (s2 * s2) + (s2 + alpha) * (s2 + alpha) =
      (s2 * s2) * (r + 2 * (alpha / s2) + (alpha / s2) * (alpha / s2)) := by
    have h1 : (s2 * s2) * (alpha / s2) = alpha * s2 := by grind
    have h2 : (s2 * s2) * ((alpha / s2) * (alpha / s2)) = alpha * alpha := by grind
    grind
  have hnum1_eq : (r * s2 + alpha) * (r * s2 + alpha) =
      (s2 * s2) * ((r + alpha / s2) * (r + alpha / s2)) := by
    have h1 : s2 * (alpha / s2) = alpha := by grind
    have h2 : r * s2 + alpha = s2 * (r + alpha / s2) := by grind
    grind
  rw [hnum1_eq, hden1_eq]
  exact mul_div_mul_cancel_left hden2_ne hs2_sq_ne

/-- Exact algebraic difference factorization powering strict anti-monotonicity of `d_PR(r, Pe)`. -/
theorem t1_dpr_diff_identity (r p1 p2 : F) :
    (r + p1) * (r + p1) * (r + 2 * p2 + p2 * p2) -
    (r + p2) * (r + p2) * (r + 2 * p1 + p1 * p1) =
    (r - 1) * (p2 - p1) * (r * (p1 + p2) + 2 * p1 * p2) := by
  grind

/-- T1b: Pure isotropic zero-drift exploration (`Pe = 0`) achieves exact rank `r`
    and strictly exceeds any non-zero drift regime (`Pe > 0`). -/
theorem t1b_dpr_isotropic_max {r pe : F} (hr : 1 < r) (hpe : 0 < pe) :
    dprPeclet r 0 = r ∧ dprPeclet r pe < dprPeclet r 0 := by
  unfold dprPeclet
  have hr_ne : r ≠ 0 := by grind
  have h0 : ((r + 0) * (r + 0)) / (r + 2 * 0 + 0 * 0) = r := by grind
  refine ⟨h0, ?_⟩
  rw [h0]
  have hpe_sq : 0 < pe * pe := mul_pos hpe hpe
  have hden : 0 < r + 2 * pe + pe * pe := by grind
  rw [div_lt_iff hden]
  have hdiff : r * (r + 2 * pe + pe * pe) - (r + pe) * (r + pe) = (r - 1) * (pe * pe) := by grind
  have hpos : 0 < (r - 1) * (pe * pe) := mul_pos (by grind) hpe_sq
  grind

/-- T1c: Strict monotone geometric collapse: increasing Péclet drift `0 ≤ p1 < p2`
    strictly lowers effective participation ratio `d_PR(r, p2) < d_PR(r, p1)`. -/
theorem t1c_dpr_strict_anti_monotone {r p1 p2 : F}
    (hr : 1 < r) (hp1 : 0 ≤ p1) (h12 : p1 < p2) :
    dprPeclet r p2 < dprPeclet r p1 := by
  unfold dprPeclet
  have hp2 : 0 < p2 := by grind
  have hd1 : 0 < r + 2 * p1 + p1 * p1 := by have := sq_nonneg p1; grind
  have hd2 : 0 < r + 2 * p2 + p2 * p2 := by have := mul_pos hp2 hp2; grind
  have hd1_ne : r + 2 * p1 + p1 * p1 ≠ 0 := by grind
  have hd2_ne : r + 2 * p2 + p2 * p2 ≠ 0 := by grind
  have hd12 : 0 < (r + 2 * p1 + p1 * p1) * (r + 2 * p2 + p2 * p2) := mul_pos hd1 hd2
  have hpos1 : 0 < (r - 1) * (p2 - p1) := mul_pos (by grind) (by grind)
  have hpos2 : 0 < r * (p1 + p2) + 2 * p1 * p2 := by
    have h1 : 0 < r * (p1 + p2) := mul_pos (by grind) (by grind)
    have h2 : 0 ≤ 2 * p1 * p2 := mul_nonneg (mul_nonneg (by grind) hp1) (by grind)
    grind
  have hnum_pos : 0 < (r - 1) * (p2 - p1) * (r * (p1 + p2) + 2 * p1 * p2) :=
    mul_pos hpos1 hpos2
  have hid := t1_dpr_diff_identity r p1 p2
  have hlt : (r + p2) * (r + p2) * (r + 2 * p1 + p1 * p1) <
      (r + p1) * (r + p1) * (r + 2 * p2 + p2 * p2) := by grind
  have hdiv := div_lt_div_of_pos_right hlt hd12
  have hL : ((r + p2) * (r + p2) * (r + 2 * p1 + p1 * p1)) /
      ((r + 2 * p1 + p1 * p1) * (r + 2 * p2 + p2 * p2)) =
      ((r + p2) * (r + p2)) / (r + 2 * p2 + p2 * p2) := by
    have hswap : (r + 2 * p1 + p1 * p1) * (r + 2 * p2 + p2 * p2) =
        (r + 2 * p2 + p2 * p2) * (r + 2 * p1 + p1 * p1) := by grind
    rw [hswap]
    exact mul_div_mul_cancel_right hd2_ne hd1_ne
  have hR : ((r + p1) * (r + p1) * (r + 2 * p2 + p2 * p2)) /
      ((r + 2 * p1 + p1 * p1) * (r + 2 * p2 + p2 * p2)) =
      ((r + p1) * (r + p1)) / (r + 2 * p1 + p1 * p1) :=
    mul_div_mul_cancel_right hd1_ne hd2_ne
  rw [hL, hR] at hdiv
  exact hdiv

/-- T1d: Exact asymptotic collapse to rank 1: for all `r > 1` and `Pe > 0`,
    `1 < d_PR(r, Pe) < 1 + (r - 1) * (r + 2 * Pe) / Pe^2`. -/
theorem t1d_dpr_collapse_envelope {r pe : F} (hr : 1 < r) (hpe : 0 < pe) :
    1 < dprPeclet r pe ∧
    dprPeclet r pe - 1 = ((r - 1) * (r + 2 * pe)) / (r + 2 * pe + pe * pe) ∧
    dprPeclet r pe - 1 < ((r - 1) * (r + 2 * pe)) / (pe * pe) := by
  unfold dprPeclet
  have hpe2 : 0 < pe * pe := mul_pos hpe hpe
  have hpe2_ne : pe * pe ≠ 0 := by grind
  have hden : 0 < r + 2 * pe + pe * pe := by grind
  have hden_ne : r + 2 * pe + pe * pe ≠ 0 := by grind
  have hnum_pos : 0 < (r - 1) * (r + 2 * pe) := mul_pos (by grind) (by grind)
  have hsub : ((r + pe) * (r + pe)) / (r + 2 * pe + pe * pe) - 1 =
      ((r - 1) * (r + 2 * pe)) / (r + 2 * pe + pe * pe) := by
    have halg : (r + pe) * (r + pe) - (r + 2 * pe + pe * pe) = (r - 1) * (r + 2 * pe) := by grind
    grind
  have hgt1 : 1 < ((r + pe) * (r + pe)) / (r + 2 * pe + pe * pe) := by
    have := div_pos hnum_pos hden
    grind
  refine ⟨hgt1, hsub, ?_⟩
  rw [hsub]
  have hprod_pos : 0 < (r + 2 * pe + pe * pe) * (pe * pe) := mul_pos hden hpe2
  have hlt : ((r - 1) * (r + 2 * pe)) * (pe * pe) <
      ((r - 1) * (r + 2 * pe)) * (r + 2 * pe + pe * pe) :=
    mul_lt_mul_of_pos_left (by grind) hnum_pos
  have hdiv := div_lt_div_of_pos_right hlt hprod_pos
  have hL : (((r - 1) * (r + 2 * pe)) * (pe * pe)) / ((r + 2 * pe + pe * pe) * (pe * pe)) =
      ((r - 1) * (r + 2 * pe)) / (r + 2 * pe + pe * pe) :=
    mul_div_mul_cancel_right hden_ne hpe2_ne
  have hR : (((r - 1) * (r + 2 * pe)) * (r + 2 * pe + pe * pe)) /
      ((r + 2 * pe + pe * pe) * (pe * pe)) =
      ((r - 1) * (r + 2 * pe)) / (pe * pe) := by
    have hswap : (r + 2 * pe + pe * pe) * (pe * pe) = (pe * pe) * (r + 2 * pe + pe * pe) := by grind
    rw [hswap]
    exact mul_div_mul_cancel_right hpe2_ne hden_ne
  rw [hL, hR] at hdiv
  exact hdiv

/-- T1e: Exact three-regime squared straightness separation on equal-length `k`-step walks:
    (1) Alternating 2-cycle loop: net squared displacement `= 0`
    (2) Pairwise orthogonal diffusion (`k` steps of squared norm `s2`):
        net squared displacement `= k * s2`, straightness^2 `= 1 / k`
    (3) Coherent collinear drift (`k` identical steps of squared norm `s2`):
        net squared displacement `= k^2 * s2`, straightness^2 `= 1`.
    Thus `0 < 1/k < 1` for every `k ≥ 2`, separating Loop vs Diffusion vs Coherent Drift. -/
theorem t1e_three_regime_walk_displacement {k d : Nat}
    (hk : 2 ≤ k) (s2 : F) (hs2 : 0 < s2)
    (u_orth : Fin k → Fin d → F)
    (hnorm_o : ∀ i, normSq (u_orth i) = s2)
    (horth : ∀ i j, i ≠ j → dot (u_orth i) (u_orth j) = 0)
    (v_drift : Fin d → F) (hnorm_v : normSq v_drift = s2) :
    normSq (fun c => finSum (fun i : Fin k => u_orth i c)) = Nat.cast k * s2 ∧
    normSq (fun c => finSum (fun _ : Fin k => v_drift c)) = (Nat.cast k * Nat.cast k) * s2 ∧
    (0 : F) < (Nat.cast k * s2) / ((Nat.cast k * Nat.cast k) * s2) ∧
    (Nat.cast k * s2) / ((Nat.cast k * Nat.cast k) * s2) = 1 / Nat.cast k ∧
    (1 : F) / Nat.cast k < 1 := by
  have hk_pos : (0 : F) < Nat.cast k := natCast_pos (by omega)
  have hk_ne : (Nat.cast k : F) ≠ 0 := by grind
  have hs2_ne : s2 ≠ 0 := by grind
  have hk_gt1 : (1 : F) < Nat.cast k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hm := natCast_nonneg (F := F) m
    have hstep1 : (Nat.cast (m + 1 : Nat) : F) = Nat.cast m + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    have hstep2 : (Nat.cast (m + 2 : Nat) : F) = Nat.cast (m + 1) + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    grind
  have horth_sum : normSq (fun c => finSum (fun i : Fin k => u_orth i c)) = Nat.cast k * s2 := by
    unfold normSq
    rw [dot_finSum_left]
    have hinner : ∀ i : Fin k,
        dot (u_orth i) (fun c => finSum (fun j : Fin k => u_orth j c)) = s2 := by
      intro i
      rw [dot_comm, dot_finSum_left]
      have hterm : (fun j : Fin k => dot (u_orth j) (u_orth i)) =
          (fun j : Fin k => if j = i then s2 else 0) := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          exact hnorm_o j
        · simp only [hji, ↓reduceIte]
          exact horth j i hji
      rw [hterm, finSum_ite_eq]
    rw [finSum_eq_of_eq hinner, finSum_const]
  have hdrift_sum : normSq (fun c => finSum (fun _ : Fin k => v_drift c)) =
      (Nat.cast k * Nat.cast k) * s2 := by
    have hvec : (fun c : Fin d => finSum (fun _ : Fin k => v_drift c)) =
        (fun c : Fin d => (Nat.cast k : F) * v_drift c) := by
      funext c; exact finSum_const k (v_drift c)
    rw [hvec, normSq_scale, hnorm_v]
  have hratio : (Nat.cast k * s2) / ((Nat.cast k * Nat.cast k) * s2) = 1 / Nat.cast k := by
    have h1 : (Nat.cast k * s2) / ((Nat.cast k * Nat.cast k) * s2) =
        (1 * (Nat.cast k * s2)) / (Nat.cast k * (Nat.cast k * s2)) := by grind
    rw [h1]
    have hks_ne : (Nat.cast k : F) * s2 ≠ 0 := by have := mul_pos hk_pos hs2; grind
    exact mul_div_mul_cancel_right hk_ne hks_ne
  have hpos_r : (0 : F) < 1 / Nat.cast k := inv_pos hk_pos
  have hlt1 : (1 : F) / Nat.cast k < 1 := by
    rw [div_lt_iff hk_pos]; grind
  refine ⟨horth_sum, hdrift_sum, ?_, hratio, hlt1⟩
  rwa [hratio]

/-- T1f: Exact 2-cycle loop cancellation: any alternating walk `(+v, -v, ..., +v, -v)` has zero net displacement. -/
theorem t1f_alternating_loop_zero_displacement {m d : Nat} (v : Fin d → F) :
    normSq (fun c => finSum (fun _ : Fin m => v c + (-v c))) = 0 := by
  have h0 : (fun c : Fin d => finSum (fun _ : Fin m => v c + (-v c))) = (fun _ => 0) := by
    funext c
    have hinner : (fun _ : Fin m => v c + (-v c)) = (fun _ => 0) := funext (fun _ => by grind)
    rw [hinner, finSum_zero]
  rw [h0, normSq_eq_zero_iff]
  intro _; rfl

end Theorem1

/- ============================================================================
   THEOREM 2 (T2): SOFTMAX MOE ROUTER MARGIN PHASE-COLLAPSE BOUND
   ============================================================================ -/

section Theorem2

variable {F : Type} [RealExpField F]
open RealExpField

/-- Softmax denominator `Z(z) = ∑_j exp(z_j)`. -/
def softmaxZ {E : Nat} (z : Fin E → F) : F :=
  finSum (fun j => exp (z j))

/-- Softmax probability `p_i(z) = exp(z_i) / Z(z)`. -/
def softmaxP {E : Nat} (z : Fin E → F) (i : Fin E) : F :=
  exp (z i) / softmaxZ z

/-- T2a: Exact Softmax Router Margin Phase-Collapse Theorem.
    If expert `i*` beats every competitor `j ≠ i*` by logit margin `Δ`
    (`z_j ≤ z_{i*} - Δ`), then with `R = exp(Δ)` and `Em1 = E - 1`:
      (1) `p_{i*} ≥ R / (R + E - 1)`
      (2) Tail mass `∑_{j ≠ i*} p_j ≤ (E - 1) / (R + E - 1)`
      (3) Rényi-2 collision sum `∑_j p_j^2 ≥ (R / (R + E - 1))^2`. -/
theorem t2a_router_margin_phase_collapse {E : Nat} (hE : 1 ≤ E)
    (z : Fin E → F) (istar : Fin E) (delta : F)
    (hmargin : ∀ j : Fin E, j ≠ istar → z j ≤ z istar - delta) :
    exp delta / (exp delta + (Nat.cast E - 1)) ≤ softmaxP z istar ∧
    finSum (fun j => if j = istar then 0 else softmaxP z j) ≤
      (Nat.cast E - 1) / (exp delta + (Nat.cast E - 1)) ∧
    (exp delta / (exp delta + (Nat.cast E - 1))) * (exp delta / (exp delta + (Nat.cast E - 1))) ≤
      finSum (fun j => softmaxP z j * softmaxP z j) := by
  let R : F := exp delta
  let Em1 : F := Nat.cast E - 1
  change R / (R + Em1) ≤ softmaxP z istar ∧
    finSum (fun j => if j = istar then 0 else softmaxP z j) ≤ Em1 / (R + Em1) ∧
    (R / (R + Em1)) * (R / (R + Em1)) ≤ finSum (fun j => softmaxP z j * softmaxP z j)
  have hR_pos : 0 < R := exp_pos delta
  have hR_ne : R ≠ 0 := by grind
  have hEm1_nn : 0 ≤ Em1 := by
    have hE1 : (1 : F) ≤ Nat.cast E := by
      obtain ⟨m, rfl⟩ : ∃ m, E = m + 1 := ⟨E - 1, by omega⟩
      have hm := natCast_nonneg (F := F) m
      have : (Nat.cast (m + 1 : Nat) : F) = Nat.cast m + 1 := by
        rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
            Lean.Grind.Semiring.ofNat_eq_natCast]
      grind
    grind
  have hden_pos : 0 < R + Em1 := by grind
  have hden_ne : R + Em1 ≠ 0 := by grind
  have htop_pos : 0 < exp (z istar) := exp_pos (z istar)
  have hcomp_le : ∀ j : Fin E,
      (if j = istar then (0 : F) else exp (z j)) ≤
      (if j = istar then (0 : F) else exp (z istar) / R) := by
    intro j
    by_cases hj : j = istar
    · simp only [hj, ↓reduceIte]; grind
    · simp only [hj, ↓reduceIte]
      have h1 : exp (z j) ≤ exp (z istar - delta) := exp_mono (hmargin j hj)
      have h2 : exp (z istar - delta) = exp (z istar) / R := by
        have hsub : z istar - delta = z istar + (-delta) := by grind
        rw [hsub, exp_add, exp_neg_eq_inv]
        grind
      rw [← h2]; exact h1
  have htail_sum_le : finSum (fun j : Fin E => if j = istar then 0 else exp (z j)) ≤
      Em1 * (exp (z istar) / R) := by
    calc finSum (fun j : Fin E => if j = istar then 0 else exp (z j))
        ≤ finSum (fun j : Fin E => if j = istar then 0 else exp (z istar) / R) :=
            finSum_le hcomp_le
      _ = Em1 * (exp (z istar) / R) := finSum_const_except istar _
  have hZ_split : softmaxZ z = exp (z istar) +
      finSum (fun j : Fin E => if j = istar then 0 else exp (z j)) := by
    unfold softmaxZ
    exact finSum_split_at (fun j => exp (z j)) istar
  have htail_nn : 0 ≤ finSum (fun j : Fin E => if j = istar then 0 else exp (z j)) := by
    apply finSum_nonneg
    intro j
    by_cases hj : j = istar
    · simp only [hj, ↓reduceIte]; grind
    · simp only [hj, ↓reduceIte]; have := exp_pos (z j); grind
  have hZ_pos : 0 < softmaxZ z := by rw [hZ_split]; grind
  have hZ_upper : softmaxZ z ≤ exp (z istar) * (1 + Em1 / R) := by
    rw [hZ_split]
    have heq : exp (z istar) + Em1 * (exp (z istar) / R) = exp (z istar) * (1 + Em1 / R) := by grind
    grind
  have hp_lower : R / (R + Em1) ≤ softmaxP z istar := by
    unfold softmaxP
    rw [le_div_iff hZ_pos]
    have hmul : (R / (R + Em1)) * softmaxZ z ≤ (R / (R + Em1)) * (exp (z istar) * (1 + Em1 / R)) :=
      mul_le_mul_of_nonneg_left hZ_upper (div_nonneg (by grind) hden_pos)
    have hsimp : (R / (R + Em1)) * (exp (z istar) * (1 + Em1 / R)) = exp (z istar) := by grind
    grind
  have htail_mass : finSum (fun j => if j = istar then 0 else softmaxP z j) = 1 - softmaxP z istar := by
    have htot : finSum (fun j => softmaxP z j) = 1 := by
      unfold softmaxP
      have h1 : finSum (fun j => exp (z j) / softmaxZ z) =
          finSum (fun j => exp (z j)) / softmaxZ z := by
        have h2 : ∀ j, exp (z j) / softmaxZ z = exp (z j) * (1 / softmaxZ z) := fun j => by grind
        rw [finSum_eq_of_eq h2, finSum_mul_right]
        grind
      rw [h1]
      unfold softmaxZ at *
      have hne : finSum (fun j => exp (z j)) ≠ 0 := by grind
      grind
    have hsp := finSum_split_at (fun j => softmaxP z j) istar
    grind
  have htail_bound : finSum (fun j => if j = istar then 0 else softmaxP z j) ≤ Em1 / (R + Em1) := by
    rw [htail_mass]
    have h1 : 1 - R / (R + Em1) = Em1 / (R + Em1) := by grind
    grind
  have hcoll : (R / (R + Em1)) * (R / (R + Em1)) ≤ finSum (fun j => softmaxP z j * softmaxP z j) := by
    have h1 : softmaxP z istar * softmaxP z istar ≤ finSum (fun j => softmaxP z j * softmaxP z j) :=
      single_le_finSum (fun j => sq_nonneg (softmaxP z j)) istar
    have hpos_lb : 0 ≤ R / (R + Em1) := div_nonneg (by grind) hden_pos
    have hp_nn : 0 ≤ softmaxP z istar := by grind
    have h2 : (R / (R + Em1)) * (R / (R + Em1)) ≤ softmaxP z istar * softmaxP z istar := by
      have a := mul_le_mul_of_nonneg_left hp_lower hpos_lb
      have b := mul_le_mul_of_nonneg_right hp_lower hp_nn
      grind
    grind
  exact ⟨hp_lower, htail_bound, hcoll⟩

/-- T2b: Exact boundary without margin: uniform logits (`Δ = 0`) yield `p_i = 1 / E` (no collapse). -/
theorem t2b_router_uniform_no_collapse {E : Nat} (hE : 1 ≤ E) (c : F) (i : Fin E) :
    softmaxP (fun _ : Fin E => c) i = 1 / Nat.cast E := by
  unfold softmaxP softmaxZ
  rw [finSum_const]
  have hexp : exp c ≠ 0 := exp_ne_zero c
  have hEn : (Nat.cast E : F) ≠ 0 := by have := natCast_pos (F := F) (by omega : 0 < E); grind
  grind

end Theorem2

/- ============================================================================
   THEOREM 3 (T3): FACTORED COMPOSITIONAL DAG VS STRICT SINGLE-PARENT TREE
                   CAPACITY, ORTHOGONAL LINEAR READOUT & MULTI-PARENT BOUND
   ============================================================================ -/

section Theorem3

/-- Natural-number finite sum and product for exact combinatorial capacity counts. -/
def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => natFinSum (fun i : Fin _ => f i.castSucc) + f (Fin.last _)

def natFinProd : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => natFinProd (fun i : Fin _ => f i.castSucc) * f (Fin.last _)

/-- T3a (2-Factor Exact Boundary): Factored DAG (`M1 + M2`) strictly beats disjoint single tree
    (`M1 * M2`) iff `M1 ≥ 3 ∨ M2 ≥ 3`; `(2, 2)` is the unique non-trivial tie. -/
theorem t3a_two_factor_capacity_gap (M1 M2 : Nat) (h1 : 2 ≤ M1) (h2 : 2 ≤ M2) :
    (M1 + M2 < M1 * M2 ↔ (3 ≤ M1 ∨ 3 ≤ M2)) ∧ (2 + 2 = 2 * 2) := by
  refine ⟨?_, rfl⟩
  constructor
  · intro hlt
    by_cases h3 : 3 ≤ M1
    · exact Or.inl h3
    · by_cases h4 : 3 ≤ M2
      · exact Or.inr h4
      · have hm1 : M1 = 2 := by omega
        have hm2 : M2 = 2 := by omega
        subst hm1; subst hm2; omega
  · intro hor
    rcases hor with h3 | h3
    · obtain ⟨a, rfl⟩ : ∃ a, M1 = a + 3 := ⟨M1 - 3, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, M2 = b + 2 := ⟨M2 - 2, by omega⟩
      have hmul : (a + 3) * (b + 2) = a * b + 2 * a + 3 * b + 6 := by grind
      omega
    · obtain ⟨a, rfl⟩ : ∃ a, M1 = a + 2 := ⟨M1 - 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, M2 = b + 3 := ⟨M2 - 3, by omega⟩
      have hmul : (a + 2) * (b + 3) = a * b + 3 * a + 2 * b + 6 := by grind
      omega

/-- Helper: `natFinProd M ≥ 2^F` when each factor `M_r ≥ 2`. -/
theorem natFinProd_ge_two_pow {n : Nat} (M : Fin n → Nat) (hM : ∀ i, 2 ≤ M i) :
    2 ^ n ≤ natFinProd M := by
  induction n with
  | zero => simp [natFinProd]
  | succ k ih =>
      simp only [natFinProd]
      have h1 := ih (fun i => M i.castSucc) (fun i => hM i.castSucc)
      have h2 := hM (Fin.last k)
      have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := by grind
      rw [h3]
      exact Nat.mul_le_mul h1 h2

/-- T3b (Multi-Factor Strict Dominance): For ANY `F ≥ 3` semantic factor axes each with `M_r ≥ 2`
    categories, factored DAG unit count `∑ M_r` is STRICTLY smaller than single-tree leaf count `∏ M_r`. -/
theorem t3b_multi_factor_dag_strictly_beats_tree :
    ∀ {n : Nat} (_hn : 3 ≤ n) (M : Fin n → Nat) (_hM : ∀ i, 2 ≤ M i),
      natFinSum M < natFinProd M := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
      intro hn M hM
      by_cases hk : 3 ≤ k
      · simp only [natFinSum, natFinProd]
        have hlt := ih hk (fun i => M i.castSucc) (fun i => hM i.castSucc)
        have hlast := hM (Fin.last k)
        have hprod_ge : 8 ≤ natFinProd (fun i : Fin k => M i.castSucc) := by
          have hp := natFinProd_ge_two_pow (fun i : Fin k => M i.castSucc) (fun i => hM i.castSucc)
          have hpow : 8 ≤ 2 ^ k := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have h2 : 2 ^ (m + 3) = 2 ^ m * 8 := by grind
            omega
          omega
        let P := natFinProd (fun i : Fin k => M i.castSucc)
        let S := natFinSum (fun i : Fin k => M i.castSucc)
        obtain ⟨d, hd⟩ : ∃ d, M (Fin.last k) = d + 2 := ⟨M (Fin.last k) - 2, by omega⟩
        change S + M (Fin.last k) < P * M (Fin.last k)
        rw [hd]
        have hmul : P * (d + 2) = P * d + 2 * P := by grind
        have hgap : d ≤ P * d := by
          have := Nat.mul_le_mul_right d (by omega : 1 ≤ P)
          omega
        omega
      · have hk2 : k = 2 := by omega
        subst hk2
        simp only [natFinSum, natFinProd]
        have ha : 2 ≤ M ⟨0, by omega⟩ := hM ⟨0, by omega⟩
        have hb : 2 ≤ M ⟨1, by omega⟩ := hM ⟨1, by omega⟩
        have hc : 2 ≤ M ⟨2, by omega⟩ := hM ⟨2, by omega⟩
        obtain ⟨x, hx⟩ : ∃ x, M ⟨0, by omega⟩ = x + 2 := ⟨M ⟨0, by omega⟩ - 2, by omega⟩
        obtain ⟨y, hy⟩ : ∃ y, M ⟨1, by omega⟩ = y + 2 := ⟨M ⟨1, by omega⟩ - 2, by omega⟩
        obtain ⟨z, hz⟩ : ∃ z, M ⟨2, by omega⟩ = z + 2 := ⟨M ⟨2, by omega⟩ - 2, by omega⟩
        have h0 : M (Fin.last 0).castSucc.castSucc = x + 2 := hx
        have h1 : M (Fin.last 1).castSucc = y + 2 := hy
        have h2 : M (Fin.last 2) = z + 2 := hz
        rw [h0, h1, h2]
        have hexp : 1 * (x + 2) * (y + 2) * (z + 2) =
            x * y * z + 2 * x * y + 2 * x * z + 2 * y * z + 4 * x + 4 * y + 4 * z + 8 := by grind
        omega

section OrthogonalSuperposition

variable {F : Type} [OrderedField F]

/-- T3c: Exact Orthogonal Factor Superposition Readout & Pythagorean Energy Conservation.
    When `m` factor embeddings `e_r` lie in mutually orthogonal subspaces, their
    superposition `h = ∑ c_r e_r` allows exact zero-interference linear readout of EVERY
    factor `s` simultaneously (`dot h e_s = c_s * normSq(e_s)`). -/
theorem t3c_orthogonal_superposition_readout {m d : Nat}
    (e : Fin m → Fin d → F) (coeff : Fin m → F)
    (horth : ∀ r s : Fin m, r ≠ s → dot (e r) (e s) = 0) :
    let h : Fin d → F := fun k => finSum (fun r : Fin m => coeff r * e r k)
    (∀ s : Fin m, dot h (e s) = coeff s * normSq (e s)) ∧
    normSq h = finSum (fun r : Fin m => (coeff r * coeff r) * normSq (e r)) := by
  intro h
  have hread : ∀ s : Fin m, dot h (e s) = coeff s * normSq (e s) := by
    intro s
    show dot (fun k => finSum (fun r : Fin m => coeff r * e r k)) (e s) = coeff s * normSq (e s)
    rw [dot_finSum_left]
    have hterm : (fun r : Fin m => dot (fun k => coeff r * e r k) (e s)) =
        (fun r : Fin m => if r = s then coeff s * normSq (e s) else 0) := by
      funext r
      rw [dot_scale_left]
      by_cases hrs : r = s
      · subst hrs; simp [normSq]
      · simp only [hrs, ↓reduceIte, horth r s hrs]; grind
    rw [hterm, finSum_ite_eq]
  refine ⟨hread, ?_⟩
  show dot (fun k => finSum (fun r : Fin m => coeff r * e r k)) h =
      finSum (fun r : Fin m => (coeff r * coeff r) * normSq (e r))
  rw [dot_finSum_left]
  apply finSum_eq_of_eq
  intro r
  rw [dot_scale_left, dot_comm, hread r]
  grind

/-- T3d: Multi-Parent Coupling Necessity (Single-Parent Tree Impossibility).
    If a downstream linear probe/neuron `w` distinguishes composite states differing on
    factor `s` (`dot w h(c) ≠ dot w h(c')` where `c` and `c'` agree on all `r ≠ s`),
    then `w` MUST have non-zero coupling `dot w (e s) ≠ 0` to factor `s`.
    Hence any compositional detector sensitive to `k ≥ 2` factors must have in-degree `≥ k`. -/
theorem t3d_multi_parent_coupling_lower_bound {m d : Nat}
    (e : Fin m → Fin d → F) (w : Fin d → F)
    (c1 c2 : Fin m → F) (s : Fin m)
    (hagree : ∀ r : Fin m, r ≠ s → c1 r = c2 r)
    (hsens : dot w (fun k => finSum (fun r => c1 r * e r k)) ≠
             dot w (fun k => finSum (fun r => c2 r * e r k))) :
    dot w (e s) ≠ 0 := by
  intro hzero
  apply hsens
  rw [dot_comm, dot_finSum_left, dot_comm w, dot_finSum_left]
  apply finSum_eq_of_eq
  intro r
  rw [dot_scale_left, dot_scale_left]
  by_cases hrs : r = s
  · subst hrs
    rw [dot_comm (e r) w, hzero]
    grind
  · rw [hagree r hrs]

end OrthogonalSuperposition
end Theorem3

/- ============================================================================
   THEOREM 4 (T4): CROSS-LINGUAL HOURGLASS MDL PHASE BOUNDARY &
                   FALSIFIABLE REVERSAL COUNTEREXAMPLES
   ============================================================================ -/

section Theorem4

variable {F : Type} [OrderedField F]

/-- T4a: Exact algebraic Hourglass MDL phase boundary over any ordered field:
    `2L + D < L * D ↔ (L - 1) * (D - 2) > 2`. -/
theorem t4a_hourglass_mdl_phase_boundary (L D : F) :
    2 * L + D < L * D ↔ 2 < (L - 1) * (D - 2) := by
  have hid : L * D - (2 * L + D) = (L - 1) * (D - 2) - 2 := by grind
  grind

/-- T4b: Multilingual Rich-Domain Dominance: for `L ≥ 2, D ≥ 5` (or `L ≥ 3, D ≥ 4`,
    or `L ≥ 4, D ≥ 3`), hourglass factorization strictly beats disjoint language trees. -/
theorem t4b_hourglass_wins_multilingual {L D : F}
    (hreg : (2 ≤ L ∧ 5 ≤ D) ∨ (3 ≤ L ∧ 4 ≤ D) ∨ (4 ≤ L ∧ 3 ≤ D)) :
    2 * L + D < L * D := by
  rw [t4a_hourglass_mdl_phase_boundary]
  rcases hreg with ⟨hL, hD⟩ | ⟨hL, hD⟩ | ⟨hL, hD⟩
  · have h1 : (1 : F) * 3 ≤ (L - 1) * (D - 2) := by
      have a := mul_le_mul_of_nonneg_left (by grind : (3 : F) ≤ D - 2) (by grind : (0 : F) ≤ 1)
      have b := mul_le_mul_of_nonneg_right (by grind : (1 : F) ≤ L - 1) (by grind : (0 : F) ≤ D - 2)
      grind
    grind
  · have h1 : (2 : F) * 2 ≤ (L - 1) * (D - 2) := by
      have a := mul_le_mul_of_nonneg_left (by grind : (2 : F) ≤ D - 2) (by grind : (0 : F) ≤ 2)
      have b := mul_le_mul_of_nonneg_right (by grind : (2 : F) ≤ L - 1) (by grind : (0 : F) ≤ D - 2)
      grind
    grind
  · have h1 : (3 : F) * 1 ≤ (L - 1) * (D - 2) := by
      have a := mul_le_mul_of_nonneg_left (by grind : (1 : F) ≤ D - 2) (by grind : (0 : F) ≤ 3)
      have b := mul_le_mul_of_nonneg_right (by grind : (3 : F) ≤ L - 1) (by grind : (0 : F) ≤ D - 2)
      grind
    grind

/-- T4c: Falsifiable Boundary Reversals (when Hourglass LOSES to disjoint trees):
    (1) Monolingual `L = 1`: `L * D < 2L + D` for every `D`
    (2) Tiny domain `D ≤ 2` (`L ≥ 1`): `L * D < 2L + D`
    (3) Exact tie boundary `(L=2, D=4)` and `(L=3, D=3)`: `2L + D = L * D`. -/
theorem t4c_hourglass_falsifiable_reversals (L D : F) :
    ((L = 1) → L * D < 2 * L + D) ∧
    ((1 ≤ L ∧ D ≤ 2) → L * D < 2 * L + D) ∧
    ((2 : F) * 2 + 4 = 2 * 4) ∧
    ((2 : F) * 3 + 3 = 3 * 3) := by
  refine ⟨?_, ?_, by grind, by grind⟩
  · intro hL; subst hL; grind
  · intro ⟨hL, hD⟩
    have hmul : (L - 1) * (D - 2) ≤ 0 := by
      have hneg : 0 ≤ (L - 1) * (2 - D) := mul_nonneg (by grind) (by grind)
      grind
    grind

/-- T4d: Wave 1 concrete scale compression witness (`L = 18` languages, `D = 85` domains):
    exact compression factor `1530 / 121 > 12`. -/
theorem t4d_wave1_compression_witness :
    (12 : F) < ((18 : F) * 85) / (2 * 18 + 85) := by
  have hden : (0 : F) < 2 * 18 + 85 := by grind
  rw [lt_div_iff hden]
  grind

end Theorem4

/- ============================================================================
   THEOREM 5 (T5): CENTERED GRAM IDEMPOTENCE — SIMPLEX d_PR = k - 1 VS
                   COLLINEAR RANK-1 d_PR = 1 (MOTIVATING MULTI-WINDOW k)
   ============================================================================ -/

section Theorem5

variable {F : Type} [OrderedField F]

/-- Centered Gram matrix `G_{ij} = δ_{ij} - 1/k` of `k` mutually orthogonal unit states
    (exact regular `(k-1)`-simplex). -/
def simplexCenteredGram (k : Nat) : Fin k → Fin k → F :=
  fun i j => (if i = j then (1 : F) else 0) - 1 / Nat.cast k

/-- T5a: The centered Gram matrix of `k` orthogonal unit steps is an exact idempotent
    projector (`G^2 = G`) with `tr(G) = tr(G^2) = k - 1`, hence exact `d_PR = k - 1`. -/
theorem t5a_simplex_gram_idempotent_and_dpr {k : Nat} (hk : 2 ≤ k) :
    let G : Fin k → Fin k → F := simplexCenteredGram k
    matMul G G = G ∧
    matTrace G = Nat.cast k - 1 ∧
    (matTrace G * matTrace G) / matTrace (matMul G G) = Nat.cast k - 1 := by
  intro G
  have hk_pos : (0 : F) < Nat.cast k := natCast_pos (by omega)
  have hk_ne : (Nat.cast k : F) ≠ 0 := by grind
  have hkm1_pos : (0 : F) < Nat.cast k - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hm := natCast_nonneg (F := F) m
    have h1 : (Nat.cast (m + 1 : Nat) : F) = Nat.cast m + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    have h2 : (Nat.cast (m + 2 : Nat) : F) = Nat.cast (m + 1) + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    grind
  have hidem : matMul G G = G := by
    funext i j
    unfold matMul G simplexCenteredGram
    have hexp : ∀ r : Fin k,
        ((if i = r then (1 : F) else 0) - 1 / Nat.cast k) *
        ((if r = j then (1 : F) else 0) - 1 / Nat.cast k) =
        ((if r = i then (if i = j then (1 : F) else 0) else 0)
         - (if r = i then (1 / Nat.cast k) else 0))
        - (if r = j then (1 / Nat.cast k) else 0)
        + (1 / Nat.cast k) * (1 / Nat.cast k) := by
      intro r
      by_cases hri : r = i <;> by_cases hrj : r = j
      · subst hri; subst hrj; simp; grind
      · subst hri; simp [hrj]; grind
      · subst hrj; have hir : i ≠ r := Ne.symm hri; simp [hri, hir]; grind
      · have hir : i ≠ r := Ne.symm hri; simp [hri, hir, hrj]; grind
    rw [finSum_eq_of_eq hexp, finSum_add, finSum_sub, finSum_sub,
        finSum_ite_eq, finSum_ite_eq, finSum_ite_eq, finSum_const]
    have hkk : (Nat.cast k : F) * ((1 / Nat.cast k) * (1 / Nat.cast k)) = 1 / Nat.cast k := by grind
    rw [hkk]
    grind
  have htr : matTrace G = Nat.cast k - 1 := by
    unfold matTrace G simplexCenteredGram
    have hdiag : (fun i : Fin k => (if i = i then (1 : F) else 0) - 1 / Nat.cast k) =
        (fun _ => 1 - 1 / Nat.cast k) := funext (fun i => by simp)
    rw [hdiag, finSum_const]
    grind
  refine ⟨hidem, htr, ?_⟩
  rw [hidem, htr]
  have hne : (Nat.cast k : F) - 1 ≠ 0 := by grind
  grind

/-- T5b: Rank-1 collinear centered Gram matrix `G_{ij} = b_i b_j` with nonzero variance
    `V = ∑ b_i^2 > 0` has exact `d_PR = V^2 / V^2 = 1`, independent of window length `k`. -/
theorem t5b_collinear_gram_dpr_one {k : Nat} (b : Fin k → F) (hV : 0 < normSq b) :
    let G : Fin k → Fin k → F := fun i j => b i * b j
    matTrace G = normSq b ∧
    matTrace (matMul G G) = normSq b * normSq b ∧
    (matTrace G * matTrace G) / matTrace (matMul G G) = 1 := by
  intro G
  have htr : matTrace G = normSq b := rfl
  have htr2 : matTrace (matMul G G) = normSq b * normSq b := by
    unfold matTrace matMul G normSq dot
    have h1 : ∀ i : Fin k, finSum (fun r : Fin k => (b i * b r) * (b r * b i)) =
        (b i * b i) * finSum (fun r : Fin k => b r * b r) := by
      intro i
      rw [← finSum_mul_left]
      apply finSum_eq_of_eq; intro r; grind
    rw [finSum_eq_of_eq h1, finSum_mul_right]
  refine ⟨htr, htr2, ?_⟩
  rw [htr, htr2]
  have hne : normSq b * normSq b ≠ 0 := by have := mul_pos hV hV; grind
  grind

end Theorem5

end FormalProofs.V12_4
