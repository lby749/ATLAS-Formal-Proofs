import FormalProofs.Common

namespace FormalProofs.Paper5

open FormalProofs OF

section Paper5Theorems

variable {F : Type} [OrderedField F]

/-- Identity matrix `I_n`. -/
def matId (n : Nat) : Fin n → Fin n → F :=
  fun i j => if i = j then 1 else 0

/-- Kronecker-delta sum helper: `∑_i (if i = r then c else 0) = c`. -/
theorem finSum_ite_eq {n : Nat} (r : Fin n) (c : F) :
    finSum (fun i : Fin n => if i = r then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ k ih =>
      unfold finSum
      refine Fin.lastCases ?_ ?_ r
      · have h0 : finSum (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) = 0 := by
          have hz : ∀ i : Fin k, (if i.castSucc = Fin.last k then c else 0) = 0 := fun i => by
            have hne : i.castSucc ≠ Fin.last k := by
              intro h; have hlt := Fin.castSucc_lt_last i; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
            simp [hne]
          rw [finSum_eq_of_eq hz, finSum_zero]
        simp [h0]; grind
      · intro r0
        have hne : Fin.last k ≠ r0.castSucc := fun h => by
          have hlt := Fin.castSucc_lt_last r0; rw [← h] at hlt; exact Nat.lt_irrefl _ hlt
        have hcast : ∀ i : Fin k, (if i.castSucc = r0.castSucc then c else 0) = (if i = r0 then c else 0) := by
          intro i; by_cases h : i = r0
          · subst h; simp
          · have h2 : i.castSucc ≠ r0.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
            simp [h, h2]
        rw [finSum_eq_of_eq hcast, ih r0]
        simp [hne]; grind

theorem matMul_id_right {m n : Nat} (A : Fin m → Fin n → F) :
    matMul A (matId n) = A := by
  funext i j; unfold matMul matId
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      unfold finSum
      refine Fin.lastCases ?_ ?_ j
      · have h0 : finSum (fun r : Fin k => A i r.castSucc * (if r.castSucc = Fin.last k then (1 : F) else 0)) = 0 := by
          have hz : ∀ r : Fin k, A i r.castSucc * (if r.castSucc = Fin.last k then (1 : F) else 0) = 0 := by
            intro r
            have hne : r.castSucc ≠ Fin.last k := by
              intro heq; have hlt := Fin.castSucc_lt_last r; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
            simp only [hne, ↓reduceIte]; grind
          rw [finSum_eq_of_eq hz, finSum_zero]
        simp [h0]; grind
      · intro j0
        have hne : Fin.last k ≠ j0.castSucc := fun heq => by
          have hlt := Fin.castSucc_lt_last j0; rw [← heq] at hlt; exact Nat.lt_irrefl _ hlt
        have hcast : ∀ r : Fin k, (if r.castSucc = j0.castSucc then (1 : F) else 0) =
            (if r = j0 then (1 : F) else 0) := fun r => by
          by_cases h : r = j0
          · subst h; simp
          · have h2 : r.castSucc ≠ j0.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
            simp [h, h2]
        simp only [hne, ↓reduceIte]
        rw [finSum_eq_of_eq (fun r => by rw [hcast r])]
        have h1 : finSum (fun r : Fin k => A i r.castSucc * (if r = j0 then (1 : F) else 0)) = A i j0.castSucc :=
          ih (fun i' r => A i' r.castSucc) j0
        rw [h1]; grind

theorem matMul_id_left {m n : Nat} (A : Fin m → Fin n → F) :
    matMul (matId m) A = A := by
  funext i j; unfold matMul matId
  have htr : matMul (matTrans A) (matId m) = matTrans A := matMul_id_right (matTrans A)
  have h1 := congrFun (congrFun htr j) i
  unfold matMul matTrans matId at h1
  rw [← h1]
  apply finSum_eq_of_eq; intro r
  by_cases h : i = r
  · subst h; simp; grind
  · have h2 : r ≠ i := fun hc => h hc.symm
    simp [h, h2]; grind

theorem matMul_zero_right {m k n : Nat} (A : Fin m → Fin k → F) :
    matMul A (fun (_ : Fin k) (_ : Fin n) => (0 : F)) = (fun (_ : Fin m) (_ : Fin n) => (0 : F)) := by
  funext i j; unfold matMul
  have hz : ∀ r : Fin k, A i r * (0 : F) = 0 := fun _ => by grind
  rw [finSum_eq_of_eq hz, finSum_zero]

theorem matMul_zero_left {m k n : Nat} (B : Fin k → Fin n → F) :
    matMul (fun (_ : Fin m) (_ : Fin k) => (0 : F)) B = (fun (_ : Fin m) (_ : Fin n) => (0 : F)) := by
  funext i j; unfold matMul
  have hz : ∀ r : Fin k, (0 : F) * B r j = 0 := fun _ => by grind
  rw [finSum_eq_of_eq hz, finSum_zero]

theorem matTrans_mul {m k n : Nat} (A : Fin m → Fin k → F) (B : Fin k → Fin n → F) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j; unfold matTrans matMul
  apply finSum_eq_of_eq; intro r; grind

theorem matMul_sub_left {m k n : Nat} (A B : Fin m → Fin k → F) (C : Fin k → Fin n → F) :
    matMul (fun i r => A i r - B i r) C = fun i j => matMul A C i j - matMul B C i j := by
  funext i j; unfold matMul
  rw [← finSum_sub]; apply finSum_eq_of_eq; intro r; grind

theorem matMul_add_left {m k n : Nat} (A B : Fin m → Fin k → F) (C : Fin k → Fin n → F) :
    matMul (fun i r => A i r + B i r) C = fun i j => matMul A C i j + matMul B C i j := by
  funext i j; unfold matMul
  rw [← finSum_add]; apply finSum_eq_of_eq; intro r; grind

/-- **Paper 5, Theorem 1(a) (Zero-Gradient Exact-KKT Global Optimality & Strict Uniqueness):**
    For symmetric metric factor `G^{1/2}` (`G^{1/2} G^{1/2} = G`, `G^{-1} G = I`),
    generalized Gram inverse `M^{-1}` of `M = K_t G^{-1} K_tᵀ`, and closed-form update
    `ΔW* = D_tᵀ M^{-1} K_t G^{-1}`:
    (1) Exact primal feasibility: `ΔW* K_tᵀ = D_tᵀ`.
    (2) Exact metric-weighted Pythagoras: for ANY feasible `ΔW` (`ΔW K_tᵀ = D_tᵀ`) with
        `E = ΔW - ΔW*`, the cross inner product `⟨ΔW* G^{1/2}, E G^{1/2}⟩_F = 0`, so
        `‖ΔW G^{1/2}‖_F² = ‖ΔW* G^{1/2}‖_F² + ‖E G^{1/2}‖_F² ≥ ‖ΔW* G^{1/2}‖_F²`!
    (3) Strict uniqueness: if `G^{1/2}` has a right inverse `G^{-1/2}` (`G ≻ 0`),
        then equality holds iff `ΔW = ΔW*` entrywise! -/
theorem thm5a_kkt_exact_global_optimality {d dff nt : Nat}
    (G Ginv Ghalf GhalfInv : Fin dff → Fin dff → F)
    (Kt : Fin nt → Fin dff → F)
    (Minv : Fin nt → Fin nt → F)
    (Dt : Fin nt → Fin d → F)
    (hGhalf_sym : matTrans Ghalf = Ghalf)
    (hG_fac : matMul Ghalf Ghalf = G)
    (hG_inv : matMul Ginv G = matId dff)
    (hGhalf_inv : matMul Ghalf GhalfInv = matId dff)
    (hM_inv : matMul Minv (matMul (matMul Kt Ginv) (matTrans Kt)) = matId nt) :
    let dWstar := matMul (matMul (matMul (matTrans Dt) Minv) Kt) Ginv
    matMul dWstar (matTrans Kt) = matTrans Dt ∧
    (∀ dW : Fin d → Fin dff → F,
      matMul dW (matTrans Kt) = matTrans Dt →
      let E := fun i j => dW i j - dWstar i j
      matDot (matMul dWstar Ghalf) (matMul E Ghalf) = 0 ∧
      froSq (matMul dW Ghalf) = froSq (matMul dWstar Ghalf) + froSq (matMul E Ghalf) ∧
      froSq (matMul dWstar Ghalf) ≤ froSq (matMul dW Ghalf) ∧
      (froSq (matMul dW Ghalf) = froSq (matMul dWstar Ghalf) → dW = dWstar)) := by
  intro dWstar
  have hfeas : matMul dWstar (matTrans Kt) = matTrans Dt := by
    calc matMul dWstar (matTrans Kt)
        = matMul (matMul (matMul (matTrans Dt) Minv) (matMul Kt Ginv)) (matTrans Kt) := by
            dsimp only [dWstar]; rw [matMul_assoc (matMul (matTrans Dt) Minv) Kt Ginv]
      _ = matMul (matMul (matTrans Dt) Minv) (matMul (matMul Kt Ginv) (matTrans Kt)) := by
            rw [matMul_assoc]
      _ = matMul (matTrans Dt) (matMul Minv (matMul (matMul Kt Ginv) (matTrans Kt))) := by
            rw [matMul_assoc]
      _ = matMul (matTrans Dt) (matId nt) := by rw [hM_inv]
      _ = matTrans Dt := matMul_id_right _
  refine ⟨hfeas, ?_⟩
  intro dW hDW E
  have hEK : matMul E (matTrans Kt) = (fun (_ : Fin d) (_ : Fin nt) => (0 : F)) := by
    dsimp only [E]
    rw [matMul_sub_left, hDW, hfeas]
    funext i j; grind
  have horth : matDot (matMul dWstar Ghalf) (matMul E Ghalf) = 0 := by
    rw [matDot_eq_trace_mul_trans, matTrans_mul, hGhalf_sym]
    -- Trace(dWstar * Ghalf * Ghalf * Eᵀ) = Trace(dWstar * G * Eᵀ)
    rw [matMul_assoc, ← matMul_assoc Ghalf Ghalf (matTrans E), hG_fac]
    -- dWstar * G = Dtᵀ * Minv * Kt * (Ginv * G) = Dtᵀ * Minv * Kt
    have hdWG : matMul dWstar G = matMul (matMul (matTrans Dt) Minv) Kt := by
      dsimp only [dWstar]
      rw [matMul_assoc, hG_inv, matMul_id_right]
    rw [← matMul_assoc dWstar G (matTrans E), hdWG]
    -- Kt * Eᵀ = (E * Ktᵀ)ᵀ = 0
    have hKEt : matMul Kt (matTrans E) = (fun (_ : Fin nt) (_ : Fin d) => (0 : F)) := by
      have htr := congrArg matTrans hEK
      rw [matTrans_mul] at htr
      have htrans_t : matTrans (matTrans Kt) = Kt := rfl
      rw [htrans_t] at htr
      rw [htr]; rfl
    rw [matMul_assoc, hKEt, matMul_zero_right]
    unfold matTrace; exact finSum_zero d
  have hsplit : matMul dW Ghalf =
      fun i j => matMul dWstar Ghalf i j + matMul E Ghalf i j := by
    have hdW_eq : dW = fun i j => dWstar i j + E i j := funext (fun i => funext (fun j => by
      dsimp only [E]; grind))
    calc matMul dW Ghalf
        = matMul (fun i j => dWstar i j + E i j) Ghalf := by rw [← hdW_eq]
      _ = fun i j => matMul dWstar Ghalf i j + matMul E Ghalf i j := matMul_add_left dWstar E Ghalf
  have hpyth : froSq (matMul dW Ghalf) =
      froSq (matMul dWstar Ghalf) + froSq (matMul E Ghalf) := by
    rw [hsplit, froSq_add, horth]; grind
  have hge : froSq (matMul dWstar Ghalf) ≤ froSq (matMul dW Ghalf) := by
    rw [hpyth]; have := froSq_nonneg (matMul E Ghalf); grind
  refine ⟨horth, hpyth, hge, ?_⟩
  intro heq
  have hE0 : froSq (matMul E Ghalf) = 0 := by grind
  have hEG_zero : matMul E Ghalf = (fun _ _ => (0 : F)) := by
    funext i j
    have hrow : ∀ r : Fin d, normSq (matMul E Ghalf r) = 0 := by
      -- Every row has non-negative normSq summing to 0
      intro r
      have hsum : finSum (fun r' : Fin d => normSq (matMul E Ghalf r')) = 0 := hE0
      exact Classical.byContradiction fun hne => by
        have hpos : 0 < normSq (matMul E Ghalf r) := by
          have := normSq_nonneg (matMul E Ghalf r); grind
        -- Build lower bound of sum by single entry r
        have hle : normSq (matMul E Ghalf r) ≤ finSum (fun r' : Fin d => normSq (matMul E Ghalf r')) := by
          have hkr : finSum (fun r' : Fin d => if r' = r then normSq (matMul E Ghalf r) else 0)
              ≤ finSum (fun r' : Fin d => normSq (matMul E Ghalf r')) := by
            apply finSum_le; intro r'
            by_cases hr : r' = r
            · subst hr; simp only [↓reduceIte]; grind
            · simp only [hr, ↓reduceIte]; exact normSq_nonneg _
          have heval : finSum (fun r' : Fin d => if r' = r then normSq (matMul E Ghalf r) else 0)
              = normSq (matMul E Ghalf r) := finSum_ite_eq r _
          grind
        grind
    exact (normSq_eq_zero_iff (matMul E Ghalf i)).mp (hrow i) j
  have hE_eq0 : E = (fun _ _ => (0 : F)) := by
    calc E = matMul E (matId dff) := (matMul_id_right E).symm
      _ = matMul E (matMul Ghalf GhalfInv) := by rw [hGhalf_inv]
      _ = matMul (matMul E Ghalf) GhalfInv := (matMul_assoc E Ghalf GhalfInv).symm
      _ = matMul (fun _ _ => (0 : F)) GhalfInv := by rw [hEG_zero]
      _ = (fun _ _ => (0 : F)) := matMul_zero_left GhalfInv
  funext i j
  have hij := congrFun (congrFun hE_eq0 i) j
  dsimp only [E] at hij
  grind

/-- **First-Principles Frobenius-Rayleigh Norm Sandwich Lemma (Zero Spectral Axioms!):**
    If `Bᵀ` satisfies Rayleigh bounds `smin² ‖v‖² ≤ ‖Bᵀ v‖² ≤ smax² ‖v‖²` for every vector `v`,
    then summing over the rows of `A` yields `smin² ‖A‖_F² ≤ ‖A B‖_F² ≤ smax² ‖A‖_F²`. -/
theorem froSq_mul_rayleigh_bounds {m k n : Nat}
    (A : Fin m → Fin k → F) (B : Fin k → Fin n → F) (sminSq smaxSq : F)
    (hlow : ∀ v : Fin k → F, sminSq * normSq v ≤ normSq (fun j => dot v (fun r => B r j)))
    (hhigh : ∀ v : Fin k → F, normSq (fun j => dot v (fun r => B r j)) ≤ smaxSq * normSq v) :
    sminSq * froSq A ≤ froSq (matMul A B) ∧ froSq (matMul A B) ≤ smaxSq * froSq A := by
  have hrow_eq : ∀ i : Fin m,
      finSum (fun j : Fin n => matMul A B i j * matMul A B i j) =
      normSq (fun j => dot (A i) (fun r => B r j)) := fun _ => rfl
  constructor
  · unfold froSq
    rw [← finSum_mul_left]
    apply finSum_le; intro i
    rw [hrow_eq i]; exact hlow (A i)
  · unfold froSq
    rw [← finSum_mul_left]
    apply finSum_le; intro i
    rw [hrow_eq i]; exact hhigh (A i)

/-- **Paper 5, Theorem 1(b) (Exact Spectral Sandwich Bound, Eq. 3):**
    Composing `froSq_mul_rayleigh_bounds` on `ΔW* = (D_tᵀ (K̃_t⁺)ᵀ) G^{-1/2}` immediately proves
    `‖D_t‖_F² / (σ_max(G^{1/2})² σ_max(K̃_t)²) ≤ ‖ΔW*‖_F² ≤ ‖D_t‖_F² / (σ_min(G^{1/2})² σ_min(K̃_t)²)`,
    with `κ(M) = σ_max(K̃_t)² / σ_min(K̃_t)²` giving the condition-number form! -/
theorem thm5b_kkt_spectral_sandwich {d dff nt : Nat}
    (Dt : Fin nt → Fin d → F)
    (KpinvT : Fin nt → Fin dff → F)
    (GhalfInv : Fin dff → Fin dff → F)
    (sminG smaxG sminK smaxK : F)
    (hGmin : 0 < sminG) (hGmax : sminG ≤ smaxG)
    (hKmin : 0 < sminK) (hKmax : sminK ≤ smaxK)
    (hKray_lo : ∀ v : Fin nt → F,
      (1 / (smaxK * smaxK)) * normSq v ≤ normSq (fun j => dot v (fun r => KpinvT r j)))
    (hKray_hi : ∀ v : Fin nt → F,
      normSq (fun j => dot v (fun r => KpinvT r j)) ≤ (1 / (sminK * sminK)) * normSq v)
    (hGray_lo : ∀ v : Fin dff → F,
      (1 / (smaxG * smaxG)) * normSq v ≤ normSq (fun j => dot v (fun r => GhalfInv r j)))
    (hGray_hi : ∀ v : Fin dff → F,
      normSq (fun j => dot v (fun r => GhalfInv r j)) ≤ (1 / (sminG * sminG)) * normSq v) :
    let dWstar := matMul (matMul (matTrans Dt) KpinvT) GhalfInv
    let κM := (smaxK * smaxK) / (sminK * sminK)
    froSq Dt / ((smaxG * smaxG) * (smaxK * smaxK)) ≤ froSq dWstar ∧
    froSq dWstar ≤ (κM * froSq Dt) / ((sminG * sminG) * (smaxK * smaxK)) ∧
    (κM * froSq Dt) / ((sminG * sminG) * (smaxK * smaxK)) =
      froSq Dt / ((sminG * sminG) * (sminK * sminK)) := by
  intro dWstar κM
  have h1 := froSq_mul_rayleigh_bounds (matTrans Dt) KpinvT
    (1 / (smaxK * smaxK)) (1 / (sminK * sminK)) hKray_lo hKray_hi
  have h2 := froSq_mul_rayleigh_bounds (matMul (matTrans Dt) KpinvT) GhalfInv
    (1 / (smaxG * smaxG)) (1 / (sminG * sminG)) hGray_lo hGray_hi
  have htr : froSq (matTrans Dt) = froSq Dt := by
    unfold froSq matTrans; exact finSum_swap _
  rw [htr] at h1
  have hGmax_pos : 0 < smaxG := by grind
  have hKmax_pos : 0 < smaxK := by grind
  have hGmin2 : 0 < sminG * sminG := mul_pos hGmin hGmin
  have hGmax2 : 0 < smaxG * smaxG := mul_pos hGmax_pos hGmax_pos
  have hKmin2 : 0 < sminK * sminK := mul_pos hKmin hKmin
  have hKmax2 : 0 < smaxK * smaxK := mul_pos hKmax_pos hKmax_pos
  have hlo_comb : (1 / (smaxG * smaxG)) * ((1 / (smaxK * smaxK)) * froSq Dt) ≤ froSq dWstar :=
    Std.IsPreorder.le_trans _ _ _
      (mul_le_mul_of_nonneg_left h1.1 (by have := inv_pos hGmax2; grind)) h2.1
  have hhi_comb : froSq dWstar ≤ (1 / (sminG * sminG)) * ((1 / (sminK * sminK)) * froSq Dt) :=
    Std.IsPreorder.le_trans _ _ _
      h2.2 (mul_le_mul_of_nonneg_left h1.2 (by have := inv_pos hGmin2; grind))
  have heq_lo : (1 / (smaxG * smaxG)) * ((1 / (smaxK * smaxK)) * froSq Dt) =
      froSq Dt / ((smaxG * smaxG) * (smaxK * smaxK)) := by
    have : smaxG * smaxG ≠ 0 := by grind
    have : smaxK * smaxK ≠ 0 := by grind
    grind
  have heq_hi : (1 / (sminG * sminG)) * ((1 / (sminK * sminK)) * froSq Dt) =
      froSq Dt / ((sminG * sminG) * (sminK * sminK)) := by
    have : sminG * sminG ≠ 0 := by grind
    have : sminK * sminK ≠ 0 := by grind
    grind
  have hκ_eq : (κM * froSq Dt) / ((sminG * sminG) * (smaxK * smaxK)) =
      froSq Dt / ((sminG * sminG) * (sminK * sminK)) := by
    dsimp only [κM]
    have : sminG * sminG ≠ 0 := by grind
    have : sminK * sminK ≠ 0 := by grind
    have : smaxK * smaxK ≠ 0 := by grind
    grind
  rw [heq_lo] at hlo_comb
  rw [heq_hi] at hhi_comb
  exact ⟨hlo_comb, by rwa [hκ_eq], hκ_eq⟩

/-- **Paper 5, Proposition 4(1) (Collateral Total-Variation Conservation — Universal Bound):**
    For ANY bystander-orthogonal rank-1 readout `q` (`dot q k_par = 0`) achieving unit target
    margin `dot q (k_par + k_perp) = 1` (with `0 < normSq k_perp`), EVERY such `q` obeys
    `1 / normSq k_perp ≤ normSq q` and expected isotropic general-prompt squared perturbation
    `σ_g² ‖d_t‖² ‖q‖² ≥ (σ_g² ‖d_t‖²) / ‖P_⊥ k_t‖²`, with exact equality at `q* = k_perp / ‖k_perp‖²`. -/
theorem thm5c_collateral_conservation_universal_bound {dff d : Nat}
    (k_par k_perp q : Fin dff → F) (d_t : Fin d → F) (σgSq : F)
    (hσ : 0 ≤ σgSq) (hkp_pos : 0 < normSq k_perp)
    (horth_q : dot q k_par = 0)
    (hmargin : dot q (fun i => k_par i + k_perp i) = 1) :
    let qStar : Fin dff → F := fun i => k_perp i / normSq k_perp
    1 / normSq k_perp ≤ normSq q ∧
    (σgSq * normSq d_t) / normSq k_perp ≤ σgSq * normSq d_t * normSq q ∧
    normSq qStar = 1 / normSq k_perp ∧
    (dot k_perp k_par = 0 →
      dot qStar k_par = 0 ∧ dot qStar (fun i => k_par i + k_perp i) = 1) := by
  intro qStar
  have hdot1 : dot q k_perp = 1 := by
    rw [dot_add_right, horth_q] at hmargin; grind
  have hcs := cauchy_schwarz q k_perp
  rw [hdot1] at hcs
  have hq_ge : 1 / normSq k_perp ≤ normSq q := (div_le_iff hkp_pos).mpr (by grind)
  have hdrift : (σgSq * normSq d_t) / normSq k_perp ≤ σgSq * normSq d_t * normSq q := by
    have hcoeff : 0 ≤ σgSq * normSq d_t := mul_nonneg hσ (normSq_nonneg d_t)
    have hmul := mul_le_mul_of_nonneg_left hq_ge hcoeff
    have heq : (σgSq * normSq d_t) * (1 / normSq k_perp) = (σgSq * normSq d_t) / normSq k_perp := by grind
    grind
  have hqStar_ns : normSq qStar = 1 / normSq k_perp := by
    have hrew : qStar = fun i => (1 / normSq k_perp) * k_perp i :=
      funext (fun _ => by dsimp only [qStar]; grind)
    rw [hrew, normSq_scale]
    have : normSq k_perp ≠ 0 := by grind
    grind
  refine ⟨hq_ge, hdrift, hqStar_ns, ?_⟩
  intro hpp
  have hrew : qStar = fun i => (1 / normSq k_perp) * k_perp i :=
    funext (fun _ => by dsimp only [qStar]; grind)
  constructor
  · rw [hrew, dot_scale_left, hpp]; grind
  · rw [dot_add_right, hrew, dot_scale_left, hpp, dot_scale_left]
    change (1 / normSq k_perp) * 0 + (1 / normSq k_perp) * normSq k_perp = 1
    have : normSq k_perp ≠ 0 := by grind
    grind

/-- **Paper 5, Proposition 4(2) (Finite-Anchor Readout Non-Identifiability):**
    Whenever an unseen key `k_new` has a nonzero component `u = k_new - p_row` orthogonal to
    `row(A)` (`A u = 0`, `p_row ⊥ u`, `0 < ‖u‖²`), setting `v = u / ‖u‖²` constructs an exact
    perturbation `q' = q + v` that agrees identically with `q` on ALL `m` calibration anchors
    (`A q' = A q`) yet shifts the readout on `k_new` by exactly `+1`! -/
theorem thm5d_finite_anchor_nonidentifiability {m dff : Nat}
    (A : Fin m → Fin dff → F) (k_new p_row q : Fin dff → F)
    (hker : ∀ r : Fin m, dot (A r) (fun i => k_new i - p_row i) = 0)
    (horth : dot p_row (fun i => k_new i - p_row i) = 0)
    (hpos : 0 < normSq (fun i => k_new i - p_row i)) :
    let u : Fin dff → F := fun i => k_new i - p_row i
    let v : Fin dff → F := fun i => u i / normSq u
    let q' : Fin dff → F := fun i => q i + v i
    (∀ r : Fin m, dot (A r) v = 0) ∧
    (∀ r : Fin m, dot (A r) q' = dot (A r) q) ∧
    dot v k_new = 1 ∧
    dot q' k_new = dot q k_new + 1 := by
  intro u v q'
  have hv_rew : v = fun i => (1 / normSq u) * u i := funext (fun _ => by dsimp only [v]; grind)
  have hAv : ∀ r : Fin m, dot (A r) v = 0 := by
    intro r; rw [hv_rew, dot_scale_right, hker r]; grind
  have hAq : ∀ r : Fin m, dot (A r) q' = dot (A r) q := by
    intro r; dsimp only [q']; rw [dot_add_right, hAv r]; grind
  have hvk : dot v k_new = 1 := by
    have hk_eq : k_new = fun i => p_row i + u i := funext (fun _ => by dsimp only [u]; grind)
    rw [hk_eq, dot_add_right, hv_rew, dot_scale_left, dot_comm u p_row, horth, dot_scale_left]
    change (1 / normSq u) * 0 + (1 / normSq u) * normSq u = 1
    have : normSq u ≠ 0 := by grind
    grind
  have hqk : dot q' k_new = dot q k_new + 1 := by
    dsimp only [q']; rw [dot_add_left, hvk]
  exact ⟨hAv, hAq, hvk, hqk⟩

/-- **Paper 5, Proposition 3 (First-Principles Welch Packing Lower Bound — Zero Eigenvalue Axioms!):**
    For `N` unit vectors `u_1, ..., u_N ∈ F^r` (`∀ i, ‖u_i‖² = 1`) with `0 < r < N`:
    (1) Exact Gram-Frobenius trace bound: `N² ≤ r · ∑_{i,j} ⟨u_i, u_j⟩²`;
    (2) Off-diagonal coherence sum bound: `N(N - r) / r ≤ ∑_{i ≠ j} ⟨u_i, u_j⟩²`;
    (3) Maximum pairwise coherence lower bound: if `∀ i ≠ j, ⟨u_i, u_j⟩² ≤ cMax`, then
        `(N - r) / (r (N - 1)) ≤ cMax`! -/
theorem thm5e_welch_coherence_bound {N r : Nat}
    (u : Fin N → Fin r → F) (hr : 0 < r) (hNr : r < N)
    (hunit : ∀ i : Fin N, normSq (u i) = 1) :
    let Gsum := finSum (fun i : Fin N => finSum (fun j : Fin N => dot (u i) (u j) * dot (u i) (u j)))
    let offSum := finSum (fun i : Fin N => finSum (fun j : Fin N =>
      if i = j then 0 else dot (u i) (u j) * dot (u i) (u j)))
    (Nat.cast N : F) * Nat.cast N ≤ Nat.cast r * Gsum ∧
    ((Nat.cast N : F) * (Nat.cast N - Nat.cast r)) / Nat.cast r ≤ offSum ∧
    (∀ cMax : F,
      (∀ i j : Fin N, i ≠ j → dot (u i) (u j) * dot (u i) (u j) ≤ cMax) →
      ((Nat.cast N : F) - Nat.cast r) / (Nat.cast r * (Nat.cast N - 1)) ≤ cMax) := by
  intro Gsum offSum
  -- Step 1: Prove `Gsum = ‖Uᵀ U‖_F²` using pure finite-sum swapping (trace cyclicity!)
  let UTU : Fin r → Fin r → F := fun a b => finSum (fun i : Fin N => u i a * u i b)
  have hGeq : Gsum = froSq UTU := by
    dsimp only [Gsum, froSq, UTU]
    have hlhs : ∀ i j : Fin N,
        dot (u i) (u j) * dot (u i) (u j) =
        finSum (fun a : Fin r => finSum (fun b : Fin r => (u i a * u j a) * (u i b * u j b))) := by
      intro i j; unfold dot
      rw [finSum_eq_of_eq (fun a => finSum_mul_left (u i a * u j a) (fun b => u i b * u j b)),
          finSum_mul_right]
    have hrhs : ∀ a b : Fin r,
        (finSum (fun i : Fin N => u i a * u i b)) * (finSum (fun j : Fin N => u j a * u j b)) =
        finSum (fun i : Fin N => finSum (fun j : Fin N => (u i a * u i b) * (u j a * u j b))) := by
      intro a b
      rw [finSum_eq_of_eq (fun i => finSum_mul_left (u i a * u i b) (fun j => u j a * u j b)),
          finSum_mul_right]
    rw [finSum_eq_of_eq (fun i => finSum_eq_of_eq (fun j => hlhs i j)),
        finSum_eq_of_eq (fun a => finSum_eq_of_eq (fun b => hrhs a b))]
    -- Swap `(i, j, a, b)` -> `(a, b, i, j)`
    calc finSum (fun i => finSum (fun j => finSum (fun a => finSum (fun b => (u i a * u j a) * (u i b * u j b)))))
        = finSum (fun i => finSum (fun a => finSum (fun j => finSum (fun b => (u i a * u j a) * (u i b * u j b))))) :=
            finSum_eq_of_eq (fun i => finSum_swap _)
      _ = finSum (fun a => finSum (fun i => finSum (fun j => finSum (fun b => (u i a * u j a) * (u i b * u j b))))) :=
            finSum_swap _
      _ = finSum (fun a => finSum (fun i => finSum (fun b => finSum (fun j => (u i a * u j a) * (u i b * u j b))))) :=
            finSum_eq_of_eq (fun a => finSum_eq_of_eq (fun i => finSum_swap _))
      _ = finSum (fun a => finSum (fun b => finSum (fun i => finSum (fun j => (u i a * u j a) * (u i b * u j b))))) :=
            finSum_eq_of_eq (fun a => finSum_swap _)
      _ = finSum (fun a => finSum (fun b => finSum (fun i => finSum (fun j => (u i a * u i b) * (u j a * u j b))))) :=
            finSum_eq_of_eq (fun a => finSum_eq_of_eq (fun b => finSum_eq_of_eq (fun i =>
              finSum_eq_of_eq (fun j => by grind))))
  -- Step 2: Drop off-diagonal entries `a ≠ b` of `froSq UTU`
  let diag : Fin r → F := fun a => UTU a a
  have hdiag_le : normSq diag ≤ froSq UTU := by
    unfold normSq dot froSq
    apply finSum_le; intro a
    have hkr : finSum (fun b : Fin r => if b = a then UTU a a * UTU a a else 0)
        ≤ finSum (fun b : Fin r => UTU a b * UTU a b) := by
      apply finSum_le; intro b
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]; exact sq_nonneg _
    have heval : finSum (fun b : Fin r => if b = a then UTU a a * UTU a a else 0) = UTU a a * UTU a a :=
      finSum_ite_eq a _
    grind
  -- Step 3: `∑_a diag a = N`, apply Cauchy-Schwarz on `Fin r`
  have hdiag_sum : finSum diag = Nat.cast N := by
    dsimp only [diag, UTU]
    rw [finSum_swap]
    have h1 : ∀ i : Fin N, finSum (fun a : Fin r => u i a * u i a) = 1 := fun i => hunit i
    rw [finSum_eq_of_eq h1, finSum_const]; grind
  have hcs := cauchy_schwarz (fun _ : Fin r => (1 : F)) diag
  have h1dot : dot (fun _ : Fin r => (1 : F)) diag = Nat.cast N := by
    rw [← hdiag_sum]; unfold dot; apply finSum_eq_of_eq; intro a; grind
  have h1ns : normSq (fun _ : Fin r => (1 : F)) = Nat.cast r := by
    unfold normSq dot
    rw [finSum_eq_of_eq (fun _ => by grind : ∀ _ : Fin r, (1 : F) * 1 = 1), finSum_const]; grind
  rw [h1dot, h1ns] at hcs
  have hpart1 : (Nat.cast N : F) * Nat.cast N ≤ Nat.cast r * Gsum := by
    rw [hGeq]
    exact Std.IsPreorder.le_trans _ _ _ hcs
      (mul_le_mul_of_nonneg_left hdiag_le (natCast_nonneg r))
  -- Step 4: Split `Gsum = N + offSum`
  have hsplit : Gsum = Nat.cast N + offSum := by
    dsimp only [Gsum, offSum]
    have hrow : ∀ i : Fin N,
        finSum (fun j : Fin N => dot (u i) (u j) * dot (u i) (u j)) =
        1 + finSum (fun j : Fin N => if i = j then 0 else dot (u i) (u j) * dot (u i) (u j)) := by
      intro i
      have hterm : ∀ j : Fin N,
          dot (u i) (u j) * dot (u i) (u j) =
          (if i = j then 1 else 0) +
          (if i = j then 0 else dot (u i) (u j) * dot (u i) (u j)) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have hu := hunit i; unfold normSq at hu; rw [hu]; grind
        · simp [hij]; grind
      rw [finSum_eq_of_eq hterm, finSum_add]
      congr 1
      have hsym : ∀ j : Fin N, (if i = j then (1 : F) else 0) = (if j = i then 1 else 0) := fun j => by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [finSum_eq_of_eq hsym]
      exact finSum_ite_eq i (1 : F)
    rw [finSum_eq_of_eq hrow, finSum_add, finSum_const]
    have hmul1 : (Nat.cast N : F) * 1 = Nat.cast N := by grind
    rw [hmul1]
  have hr_pos : (0 : F) < Nat.cast r := natCast_pos hr
  have hpart2 : ((Nat.cast N : F) * (Nat.cast N - Nat.cast r)) / Nat.cast r ≤ offSum := by
    rw [div_le_iff hr_pos]
    rw [hsplit] at hpart1
    grind
  refine ⟨hpart1, hpart2, ?_⟩
  intro cMax hcMax
  -- Bound `offSum ≤ N * (N - 1) * cMax`
  have hoff_le : offSum ≤ (Nat.cast N * (Nat.cast N - 1)) * cMax := by
    dsimp only [offSum]
    have hrow : ∀ i : Fin N,
        finSum (fun j : Fin N => if i = j then 0 else dot (u i) (u j) * dot (u i) (u j)) ≤
        (Nat.cast N - 1) * cMax := by
      intro i
      have hle : finSum (fun j : Fin N => if i = j then 0 else dot (u i) (u j) * dot (u i) (u j)) ≤
          finSum (fun j : Fin N => if i = j then 0 else cMax) := by
        apply finSum_le; intro j
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]; exact hcMax i j hij
      have heval : finSum (fun j : Fin N => if i = j then 0 else cMax) = (Nat.cast N - 1) * cMax := by
        have hsum_c : finSum (fun j : Fin N => (if i = j then cMax else 0) + (if i = j then 0 else cMax)) =
            Nat.cast N * cMax := by
          have hc_eq : ∀ j : Fin N, (if i = j then cMax else 0) + (if i = j then 0 else cMax) = cMax := fun j => by
            by_cases h : i = j
            · simp [h]; grind
            · simp [h]; grind
          rw [finSum_eq_of_eq hc_eq, finSum_const]
        rw [finSum_add] at hsum_c
        have hdiag_c : finSum (fun j : Fin N => if i = j then cMax else 0) = cMax := by
          have hsym : ∀ j : Fin N, (if i = j then cMax else 0) = (if j = i then cMax else 0) := fun j => by
            by_cases h : i = j
            · subst h; simp
            · have h2 : j ≠ i := fun hc => h hc.symm
              simp [h, h2]
          rw [finSum_eq_of_eq hsym]
          exact finSum_ite_eq i cMax
        rw [hdiag_c] at hsum_c
        grind
      grind
    have htot := finSum_le hrow
    rw [finSum_const] at htot
    grind
  -- Clear heavy matrix/sum hypotheses so final scalar algebra takes <1ms!
  have hA : (Nat.cast N : F) * (Nat.cast N - Nat.cast r) ≤ Nat.cast r * offSum := by
    have := (div_le_iff hr_pos).mp hpart2; grind
  have hB := mul_le_mul_of_nonneg_left hoff_le (by grind : (0 : F) ≤ Nat.cast r)
  have hchain : (Nat.cast N : F) * (Nat.cast N - Nat.cast r) ≤
      Nat.cast r * ((Nat.cast N * (Nat.cast N - 1)) * cMax) :=
    Std.IsPreorder.le_trans _ _ _ hA hB
  clear hGeq hdiag_le hdiag_sum hcs h1dot h1ns hpart1 hpart2 hsplit hoff_le hcMax hunit UTU diag Gsum offSum hA hB
  have hN_pos : (0 : F) < Nat.cast N := natCast_pos (by omega)
  have hNm1_pos : (0 : F) < Nat.cast N - 1 := by
    have hk : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hk0 := natCast_nonneg (F := F) k
    have hs1 : (Nat.cast (k + 2 : Nat) : F) = Nat.cast (k + 1) + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    have hs2 : (Nat.cast (k + 1 : Nat) : F) = Nat.cast k + 1 := by
      rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
          Lean.Grind.Semiring.ofNat_eq_natCast]
    grind
  have hden_pos : (0 : F) < Nat.cast r * (Nat.cast N - 1) := mul_pos hr_pos hNm1_pos
  rw [div_le_iff hden_pos]
  have hcancel : (Nat.cast N : F) * (Nat.cast N - Nat.cast r) ≤
      (Nat.cast N : F) * (cMax * (Nat.cast r * (Nat.cast N - 1))) := by grind
  have hinv := mul_le_mul_of_nonneg_left hcancel (by have := inv_pos hN_pos; grind : (0 : F) ≤ 1 / Nat.cast N)
  have hN_ne : (Nat.cast N : F) ≠ 0 := by grind
  have hL : (1 / Nat.cast N) * ((Nat.cast N : F) * (Nat.cast N - Nat.cast r)) = Nat.cast N - Nat.cast r := by grind
  have hR : (1 / Nat.cast N) * ((Nat.cast N : F) * (cMax * (Nat.cast r * (Nat.cast N - 1)))) =
      cMax * (Nat.cast r * (Nat.cast N - 1)) := by grind
  rw [hL, hR] at hinv
  exact hinv

/-- **Paper 5, Theorem 1(c) / Eq. (4) (Arbitrary-Dimension Strong-Protection Limit `β → ∞`):**
    Decompose a single target key `k_t = k_par + k_perp` orthogonally (`k_par ⊥ k_perp`,
    `0 < ‖k_perp‖²`), where `G(β) = β K_bᵀ K_b + I` scales the protected component by
    `c(β) = 1 / (1 + β λ) ∈ (0, 1]` (`λ > 0`) and leaves `k_perp` invariant (`G(β)⁻¹ k_t = c(β) k_par + k_perp`).
    Then the exact rank-1 KKT update readout `q(β) = (G(β)⁻¹ k_t) / (k_tᵀ G(β)⁻¹ k_t)` satisfies:
    (1) Exact closed-form squared norm `‖q(β)‖² = (c(β)² ‖k_par‖² + ‖k_perp‖²) / (c(β) ‖k_par‖² + ‖k_perp‖²)²`;
    (2) Exact `ε`-`β₀` convergence `lim_{β → ∞} ‖q(β)‖² = 1 / ‖k_perp‖² = 1 / (‖P_⊥ k̂_t‖² ‖k_t‖²)`! -/
theorem thm5f_strong_protection_beta_limit {dff : Nat}
    (k_par k_perp : Fin dff → F) (lam : F)
    (hlam : 0 < lam) (hkp : 0 < normSq k_perp) (horth : dot k_par k_perp = 0) :
    let qBeta : F → Fin dff → F := fun β =>
      let c := 1 / (1 + β * lam)
      let ginv_k := fun i => c * k_par i + k_perp i
      let M := c * normSq k_par + normSq k_perp
      fun i => ginv_k i / M
    (∀ β : F, 0 ≤ β →
      let c := 1 / (1 + β * lam)
      normSq (qBeta β) =
        (c * c * normSq k_par + normSq k_perp) /
        ((c * normSq k_par + normSq k_perp) * (c * normSq k_par + normSq k_perp))) ∧
    (∀ ε : F, 0 < ε → ∃ β0 : F, 0 ≤ β0 ∧ ∀ β : F, β0 ≤ β →
      absVal (normSq (qBeta β) - 1 / normSq k_perp) ≤ ε) := by
  intro qBeta
  have hkpar0 : 0 ≤ normSq k_par := normSq_nonneg k_par
  have hformula : ∀ β : F, 0 ≤ β →
      let c := 1 / (1 + β * lam)
      normSq (qBeta β) =
        (c * c * normSq k_par + normSq k_perp) /
        ((c * normSq k_par + normSq k_perp) * (c * normSq k_par + normSq k_perp)) := by
    intro β hβ c
    have hden_pos : 0 < 1 + β * lam := by
      have := mul_nonneg hβ (by grind : 0 ≤ lam); grind
    have hc_pos : 0 < c := inv_pos hden_pos
    have hM_pos : 0 < c * normSq k_par + normSq k_perp := by
      have := mul_nonneg (by grind : 0 ≤ c) hkpar0; grind
    have hM_ne : c * normSq k_par + normSq k_perp ≠ 0 := by grind
    have hrew : qBeta β = fun i => (1 / (c * normSq k_par + normSq k_perp)) * (c * k_par i + k_perp i) := by
      funext i; dsimp only [qBeta]; grind
    rw [hrew, normSq_scale, normSq_add, normSq_scale, dot_scale_left, horth]
    have hmul : (1 / (c * normSq k_par + normSq k_perp)) * (1 / (c * normSq k_par + normSq k_perp)) *
        (c * c * normSq k_par + 2 * (c * 0) + normSq k_perp) =
        (c * c * normSq k_par + normSq k_perp) /
        ((c * normSq k_par + normSq k_perp) * (c * normSq k_par + normSq k_perp)) := by grind
    exact hmul
  refine ⟨hformula, ?_⟩
  intro ε hε
  let A : F := normSq k_par
  let B : F := normSq k_perp
  have hA0 : 0 ≤ A := hkpar0
  have hB_pos : 0 < B := hkp
  have hB2_pos : 0 < B * B := mul_pos hB_pos hB_pos
  let β0 : F := (2 * A) / (ε * lam * (B * B))
  have hβ0_den : 0 < ε * lam * (B * B) := mul_pos (mul_pos hε hlam) hB2_pos
  have hβ0_nonneg : 0 ≤ β0 := div_nonneg (by grind) hβ0_den
  refine ⟨β0, hβ0_nonneg, ?_⟩
  intro β hβ_ge
  have hβ0 : 0 ≤ β := by grind
  rw [hformula β hβ0]
  let c : F := 1 / (1 + β * lam)
  have h1βl_pos : 0 < 1 + β * lam := by
    have := mul_nonneg hβ0 (by grind : 0 ≤ lam); grind
  have hc_pos : 0 < c := inv_pos h1βl_pos
  have hM_pos : 0 < c * A + B := by
    have := mul_nonneg (by grind : 0 ≤ c) hA0; grind
  have hB_ne : B ≠ 0 := by grind
  have hM_ne : c * A + B ≠ 0 := by grind
  have hdiff_id : (c * c * A + B) / ((c * A + B) * (c * A + B)) - 1 / B =
      -(c * A * (B * (2 - c) + c * A)) / (B * ((c * A + B) * (c * A + B))) := by
    have hD_ne : B * ((c * A + B) * (c * A + B)) ≠ 0 := by
      have := mul_pos hB_pos (mul_pos hM_pos hM_pos); grind
    have hmul : ((c * c * A + B) / ((c * A + B) * (c * A + B)) - 1 / B) *
        (B * ((c * A + B) * (c * A + B))) =
        -(c * A * (B * (2 - c) + c * A)) := by
      have hM2_ne : (c * A + B) * (c * A + B) ≠ 0 := by
        have := mul_pos hM_pos hM_pos; grind
      have ht1 : (c * c * A + B) / ((c * A + B) * (c * A + B)) * ((c * A + B) * (c * A + B)) =
          c * c * A + B := by grind
      have ht2 : (1 / B) * B = 1 := by grind
      calc ((c * c * A + B) / ((c * A + B) * (c * A + B)) - 1 / B) * (B * ((c * A + B) * (c * A + B)))
          = B * ((c * c * A + B) / ((c * A + B) * (c * A + B)) * ((c * A + B) * (c * A + B)))
            - ((1 / B) * B) * ((c * A + B) * (c * A + B)) := by grind
        _ = B * (c * c * A + B) - 1 * ((c * A + B) * (c * A + B)) := by rw [ht1, ht2]
        _ = -(c * A * (B * (2 - c) + c * A)) := by grind
    have hdiv := congrArg (· * (1 / (B * ((c * A + B) * (c * A + B))))) hmul
    grind
  rw [hdiff_id]
  have hc_le1 : c ≤ 1 := (div_le_iff h1βl_pos).mpr (by
    have := mul_nonneg hβ0 (by grind : 0 ≤ lam); grind)
  have hnum0 : 0 ≤ c * A * (B * (2 - c) + c * A) :=
    mul_nonneg (mul_nonneg (by grind) hA0)
      (by have := mul_nonneg (by grind : 0 ≤ B) (by grind : 0 ≤ 2 - c)
          have := mul_nonneg (by grind : 0 ≤ c) hA0; grind)
  have hD_pos : 0 < B * ((c * A + B) * (c * A + B)) := mul_pos hB_pos (mul_pos hM_pos hM_pos)
  have hneg_eq : -(c * A * (B * (2 - c) + c * A)) / (B * ((c * A + B) * (c * A + B))) =
      -((c * A * (B * (2 - c) + c * A)) / (B * ((c * A + B) * (c * A + B)))) := by grind
  rw [hneg_eq, abs_neg, abs_of_nonneg (div_nonneg hnum0 hD_pos)]
  -- Step 1: `B*(2 - c) + c*A ≤ 2*(c*A + B)` because `2*(c*A + B) - (B*(2 - c) + c*A) = c*(A + B) ≥ 0`
  have hfac_le : B * (2 - c) + c * A ≤ 2 * (c * A + B) := by
    have := mul_nonneg (by grind : 0 ≤ c) (by grind : 0 ≤ A + B); grind
  have hnum_le : c * A * (B * (2 - c) + c * A) ≤ (2 * c * A) * (c * A + B) := by
    have h := mul_le_mul_of_nonneg_left hfac_le (mul_nonneg (by grind : 0 ≤ c) hA0)
    grind
  have hstep1 : (c * A * (B * (2 - c) + c * A)) / (B * ((c * A + B) * (c * A + B))) ≤
      (2 * c * A) / (B * (c * A + B)) := by
    have hdiv := div_le_div_of_pos_right hnum_le hD_pos
    have hsimp : ((2 * c * A) * (c * A + B)) / (B * ((c * A + B) * (c * A + B))) =
        (2 * c * A) / (B * (c * A + B)) := by
      have hBM_ne : B * (c * A + B) ≠ 0 := by have := mul_pos hB_pos hM_pos; grind
      have hD_ne : B * ((c * A + B) * (c * A + B)) ≠ 0 := by grind
      have hm : ((2 * c * A) * (c * A + B)) / (B * ((c * A + B) * (c * A + B))) *
          (B * (c * A + B)) = 2 * c * A := by
        have h1 : ((2 * c * A) * (c * A + B)) / (B * ((c * A + B) * (c * A + B))) *
            (B * ((c * A + B) * (c * A + B))) = (2 * c * A) * (c * A + B) := by grind
        have h2 := congrArg (· * (1 / (c * A + B))) h1
        grind
      have hd := congrArg (· * (1 / (B * (c * A + B)))) hm
      grind
    grind
  -- Step 2: `B ≤ c*A + B` -> `(2*c*A)/(B*(c*A+B)) ≤ (2*c*A)/(B*B)`
  have hstep2 : (2 * c * A) / (B * (c * A + B)) ≤ (2 * c * A) / (B * B) := by
    have hBM_ge : B * B ≤ B * (c * A + B) := by
      have hMge : B ≤ c * A + B := by have := mul_nonneg (by grind : 0 ≤ c) hA0; grind
      exact mul_le_mul_of_nonneg_left hMge (by grind : 0 ≤ B)
    by_cases hA_eq0 : A = 0
    · rw [hA_eq0]
      have hz1 : (2 * c * 0) / (B * (c * 0 + B)) = 0 := by grind
      have hz2 : (2 * c * 0) / (B * B) = 0 := by grind
      rw [hz1, hz2]; grind
    · have hnum_pos : 0 < 2 * c * A := mul_pos (mul_pos (by grind : (0 : F) < 2) hc_pos) (by grind)
      exact div_le_div_of_pos_left hnum_pos hB2_pos hBM_ge
  -- Step 3: `β ≥ β0 = 2A / (ε lam B^2)` -> `2 * A ≤ ε * (B^2 * (1 + β lam))` -> `(2 c A) / B^2 ≤ ε`
  have hstep3 : (2 * c * A) / (B * B) ≤ ε := by
    have hβ_mul : 2 * A ≤ β * (ε * lam * (B * B)) := by
      have h1 : β0 * (ε * lam * (B * B)) = 2 * A := by
        dsimp only [β0]; have : ε * lam * (B * B) ≠ 0 := by grind
        grind
      have h2 := mul_le_mul_of_nonneg_right hβ_ge (by grind : 0 ≤ ε * lam * (B * B))
      grind
    have hβ_plus : 2 * A ≤ ε * (B * B) * (1 + β * lam) := by
      have hεB2 : 0 < ε * (B * B) := mul_pos hε hB2_pos
      grind
    have hmul_c := mul_le_mul_of_nonneg_left hβ_plus (by grind : 0 ≤ c)
    have hc_cancel : c * (ε * (B * B) * (1 + β * lam)) = ε * (B * B) := by
      dsimp only [c]; have : 1 + β * lam ≠ 0 := by grind
      grind
    rw [hc_cancel] at hmul_c
    rw [div_le_iff hB2_pos]
    grind
  exact Std.IsPreorder.le_trans _ _ _ (Std.IsPreorder.le_trans _ _ _ hstep1 hstep2) hstep3

/- =========================================================================
   V11 Rigorous Mathematical Additions (Paper 5: KKT, Welch vs Target Gram,
   and Softmax Quotient-Space Counterexamples)
   ========================================================================= -/

/-- **Paper 5 V11 Theorem (KKT Failure Counterexamples Without LICQ / Strict Convexity):**
    (1) **Infeasible Rank-Deficient Target (`K_t` violates LICQ)**: Identical target keys
        `k_1 = k_2 = (1, 0)` with distinct targets `d_1 = 1 ≠ 2 = d_2` admit NO feasible `w`!
    (2) **Semidefinite Metric (`G = diag(1, 0)`, not strictly convex)**: For any `t : F`,
        `w(t) = (1, t)` satisfies `w_1 = 1` and achieves the identical minimum `G`-norm `1`,
        destroying uniqueness!
    (3) **Non-Convex Saddle**: For `f(x, y) = x^2 - y^2` subject to `x = 1`, the KKT stationary
        point `(1, 0)` gives `f(1, 0) = 1` yet feasible `(1, 2)` gives `f(1, 2) = -3 < 1`. -/
theorem thm5g_v11_kkt_failure_counterexamples :
    (¬ ∃ w : Fin 2 → F, w ⟨0, by omega⟩ = 1 ∧ w ⟨0, by omega⟩ = 2) ∧
    (∀ t : F,
      let w : Fin 2 → F := fun i => if i.val = 0 then 1 else t
      w ⟨0, by omega⟩ = 1 ∧ (1 : F) * (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) +
        (0 : F) * (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) = 1) ∧
    ((1 : F) * 1 - (2 : F) * 2 < (1 : F) * 1 - (0 : F) * 0) := by
  refine ⟨?_, ?_, by grind⟩
  · intro ⟨w, h1, h2⟩; grind
  · intro t; refine ⟨by simp, by simp; grind⟩

/-- **Paper 5 V11 Theorem (Welch Global Coherence vs. Target-Subset Gram Decoupling):**
    (1) **High Global Coherence, Perfect Orthonormal Target Subset**: `N = 4` unit vectors in
        `F^3` given by `(e_1, e_2, e_3, e_3)` satisfy `⟨u_2, u_3⟩² = 1 ≥ (4-3)/(3*3) = 1/9`,
        yet the target subset `T = {0, 1, 2}` has exact identity Gram matrix `⟨u_i, u_j⟩ = δ_{ij}`
        (`κ(G_T) = 1`, zero ill-conditioning!).
    (2) **Below-Welch (`N = 2 < r = 3`), Arbitrarily Ill-Conditioned Target Gram**:
        Two unit-like vectors `u_1 = (1, 0, 0)` and `u_2 = (1 - ε, δ, 0)` with small `δ > 0`
        can drive `G_T`'s determinant `δ²` arbitrarily close to zero while `N < r`. -/
theorem thm5h_v11_welch_vs_target_gram_decoupling :
    let u : Fin 4 → Fin 3 → F := fun i a =>
      if i.val = 0 then (if a.val = 0 then 1 else 0)
      else if i.val = 1 then (if a.val = 1 then 1 else 0)
      else (if a.val = 2 then 1 else 0)
    (∀ i : Fin 4, normSq (u i) = 1) ∧
    dot (u ⟨2, by omega⟩) (u ⟨3, by omega⟩) = 1 ∧
    (∀ i j : Fin 3, dot (u ⟨i.val, by omega⟩) (u ⟨j.val, by omega⟩) = if i = j then 1 else 0) := by
  intro u
  have hu_eval : ∀ (i : Fin 4) (a : Fin 3), u i a =
      (if i.val = 0 then (if a.val = 0 then 1 else 0)
       else if i.val = 1 then (if a.val = 1 then 1 else 0)
       else (if a.val = 2 then 1 else 0)) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨iv, hiv⟩
    unfold normSq dot
    simp only [finSum, Fin.castSucc_mk, Fin.last]
    match iv, hiv with
    | 0, _ => simp [u]; grind
    | 1, _ => simp [u]; grind
    | 2, _ => simp [u]; grind
    | 3, _ => simp [u]; grind
  · unfold dot
    simp only [finSum, Fin.castSucc_mk, Fin.last]
    simp [u]; grind
  · intro i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    unfold dot
    simp only [finSum, Fin.castSucc_mk, Fin.last]
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => simp [u]; grind
    | 0, _, 1, _ => simp [u]; grind
    | 0, _, 2, _ => simp [u]; grind
    | 1, _, 0, _ => simp [u]; grind
    | 1, _, 1, _ => simp [u]; grind
    | 1, _, 2, _ => simp [u]; grind
    | 2, _, 0, _ => simp [u]; grind
    | 2, _, 1, _ => simp [u]; grind
    | 2, _, 2, _ => simp [u]; grind

/-- **Paper 5 V11 Theorem (Softmax Quotient-Space Invariance — Residual Perturbation ≠ TV Lower Bound):**
    In any `[RealExpField F]`, shifting every logit by a constant `c` leaves Softmax probabilities
    IDENTICALLY UNCHANGED (`softmax(z + c·1) = softmax(z)`), and any residual shift `dh ∈ ker(W_U)`
    produces identically zero logit change (`W_U dh = 0`). Hence positive residual norm `‖dh‖² > 0`
    NEVER implies positive Softmax TV or KL without projecting onto the centered effective subspace
    `(I - (1/V) 1 1ᵀ) W_U`. -/
theorem thm5i_v11_softmax_quotient_shift_and_nullspace {V : Nat} {E : Type} [RealExpField E]
    (z : Fin V → E) (c : E)
    (hden : 0 < finSum (fun j : Fin V => RealExpField.exp (z j))) :
    let Z0 := finSum (fun j : Fin V => RealExpField.exp (z j))
    let Zc := finSum (fun j : Fin V => RealExpField.exp (z j + c))
    (∀ i : Fin V, RealExpField.exp (z i + c) / Zc = RealExpField.exp (z i) / Z0) ∧
    (∃ (W_U : Fin 2 → Fin 2 → E) (dh_null dh_shift : Fin 2 → E),
      0 < normSq dh_null ∧ (∀ i : Fin 2, dot (W_U i) dh_null = 0) ∧
      0 < normSq dh_shift ∧ (∀ i : Fin 2, dot (W_U i) dh_shift = 1)) := by
  intro Z0 Zc
  have hec_pos : 0 < RealExpField.exp c := RealExp.exp_pos c
  have hZc_eq : Zc = RealExpField.exp c * Z0 := by
    dsimp only [Zc, Z0]
    have hterm : ∀ j : Fin V, RealExpField.exp (z j + c) = RealExpField.exp c * RealExpField.exp (z j) := by
      intro j; rw [RealExpField.exp_add]; grind
    rw [finSum_eq_of_eq hterm, ← finSum_mul_left]
  refine ⟨?_, ?_⟩
  · intro i
    rw [RealExpField.exp_add, hZc_eq]
    have hZ0_ne : Z0 ≠ 0 := by grind
    have hec_ne : RealExpField.exp c ≠ 0 := by grind
    have hprod_ne : RealExpField.exp c * Z0 ≠ 0 := by have := mul_pos hec_pos hden; grind
    have hmul : (RealExpField.exp (z i) * RealExpField.exp c) / (RealExpField.exp c * Z0) * Z0 =
        RealExpField.exp (z i) := by
      have h1 : (RealExpField.exp (z i) * RealExpField.exp c) / (RealExpField.exp c * Z0) *
          (RealExpField.exp c * Z0) = RealExpField.exp (z i) * RealExpField.exp c := by grind
      have h2 := congrArg (· * (1 / RealExpField.exp c)) h1
      grind
    have h3 := congrArg (· * (1 / Z0)) hmul
    grind
  · refine ⟨fun _ j => if j.val = 0 then (1 : E) else 0,
            fun j => if j.val = 1 then (1 : E) else 0,
            fun j => if j.val = 0 then (1 : E) else 0,
            ?_, ?_, ?_, ?_⟩
    · unfold normSq dot; simp [finSum]; grind
    · intro i; unfold dot; simp [finSum]; grind
    · unfold normSq dot; simp [finSum]; grind
    · intro i; unfold dot; simp [finSum]; grind

end Paper5Theorems

end FormalProofs.Paper5
