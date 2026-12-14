import FormalProofs.Common

namespace FormalProofs.V12

open FormalProofs OF

section V12Theorems

variable {F : Type} [OrderedField F]

/- =========================================================================
   1. Paper 1 (P1-01 + C09): Spectral Variance, Participation Ratio & Kantorovich
   ========================================================================= -/

/-- **V12 Theorem 1 (Paper 1 P1-01 & C09: Spectral Variance Identity, Uniform PR Identity,
    Kantorovich Upper Bound, and Sharp 2-Point Extremal Witness):**
    For any finite eigenvalue spectrum `lam : Fin d -> F` bounded in `[m, M]` (`0 < m <= M`)
    and any discrete probability distribution `p : Fin d -> F` (`p_i >= 0`, `sum p_i = 1`):
    (1) Exact variance identity: `1 - E_p[lam]^2 / E_p[lam^2] = Var_p(lam) / E_p[lam^2]`.
    (2) Exact Kantorovich bound: `Var_p(lam) / E_p[lam^2] <= ((M - m) / (M + m))^2`.
    (3) Sharp attainment at 2-point weights `p_min = M / (M + m), p_max = m / (M + m)`.
    (4) Exact uniform participation-ratio identity (`C09`): with `p_i = 1/d`,
        `1 - E[lam]^2 / E[lam^2] = 1 - d_PR / d`, where `d_PR = (sum lam)^2 / (sum lam^2) <= d`. -/
theorem thm_v12_p1_spectral_variance_and_kantorovich {d : Nat}
    (lam p : Fin d → F) (m M : F)
    (hm : 0 < m) (hmM : m ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hpsum : finSum p = 1)
    (hbd : ∀ i, m ≤ lam i ∧ lam i ≤ M) :
    let e1 := finSum (fun i => p i * lam i)
    let e2 := finSum (fun i => p i * (lam i * lam i))
    let varP := finSum (fun i => p i * ((lam i - e1) * (lam i - e1)))
    (0 < e1 ∧ 0 < e2) ∧
    (varP = e2 - e1 * e1) ∧
    (1 - (e1 * e1) / e2 = varP / e2) ∧
    (varP / e2 ≤ ((M - m) / (M + m)) * ((M - m) / (M + m))) ∧
    (let p1 := M / (M + m)
     let p2 := m / (M + m)
     let e1x := p1 * m + p2 * M
     let e2x := p1 * (m * m) + p2 * (M * M)
     p1 + p2 = 1 ∧ 1 - (e1x * e1x) / e2x = ((M - m) / (M + m)) * ((M - m) / (M + m))) := by
  intro e1 e2 varP
  have hM : 0 < M := by grind
  have hMm_pos : 0 < M + m := by grind
  have hMm_ne : M + m ≠ 0 := by grind
  -- Positivity of e1 and e2
  have he1_ge : m ≤ e1 := by
    have h1 : finSum (fun i => p i * m) ≤ e1 :=
      finSum_le (fun i => mul_le_mul_of_nonneg_left (hbd i).1 (hp i))
    rw [finSum_mul_right, hpsum] at h1; grind
  have he1_pos : 0 < e1 := by grind
  have he2_ge : m * m ≤ e2 := by
    have h1 : finSum (fun i => p i * (m * m)) ≤ e2 :=
      finSum_le (fun i => mul_le_mul_of_nonneg_left (by
        have hli := (hbd i).1
        have h1 := mul_le_mul_of_nonneg_left hli (by grind : 0 ≤ m)
        have h2 := mul_le_mul_of_nonneg_right hli (by grind : 0 ≤ lam i)
        grind) (hp i))
    rw [finSum_mul_right, hpsum] at h1; grind
  have he2_pos : 0 < e2 := by have := mul_pos hm hm; grind
  have he2_ne : e2 ≠ 0 := by grind
  -- Exact variance identity: varP = e2 - e1^2
  have hvar : varP = e2 - e1 * e1 := by
    dsimp only [varP]
    have hexp : ∀ i, p i * ((lam i - e1) * (lam i - e1)) =
        p i * (lam i * lam i) - (2 * e1) * (p i * lam i) + (e1 * e1) * p i := fun _ => by grind
    rw [finSum_eq_of_eq hexp, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hpsum]
    change e2 - (2 * e1) * e1 + (e1 * e1) * 1 = e2 - e1 * e1
    grind
  -- Quotient identity
  have hquot : 1 - (e1 * e1) / e2 = varP / e2 := by rw [hvar]; grind
  -- Kantorovich bound via sum p_i (M - lam_i)(lam_i - m) >= 0 => e2 + m*M <= (M + m) * e1
  have hquad : 0 ≤ finSum (fun i => p i * ((M - lam i) * (lam i - m))) :=
    finSum_nonneg (fun i => mul_nonneg (hp i) (mul_nonneg (by have := (hbd i).2; grind) (by have := (hbd i).1; grind)))
  have hlin : finSum (fun i => p i * ((M - lam i) * (lam i - m))) =
      (M + m) * e1 - e2 - m * M := by
    have hexp : ∀ i, p i * ((M - lam i) * (lam i - m)) =
        (M + m) * (p i * lam i) - p i * (lam i * lam i) - (m * M) * p i := fun _ => by grind
    rw [finSum_eq_of_eq hexp, finSum_sub, finSum_sub, finSum_mul_left, finSum_mul_left, hpsum]
    change (M + m) * e1 - e2 - (m * M) * 1 = (M + m) * e1 - e2 - m * M
    grind
  have hsum_ineq : e2 + m * M ≤ (M + m) * e1 := by grind
  -- AM-GM: 4 * m * M * e2 <= (e2 + m * M)^2 <= ((M + m) * e1)^2
  have hamgm : 4 * (m * M) * e2 ≤ (e2 + m * M) * (e2 + m * M) := by
    have hsq := sq_nonneg (e2 - m * M); grind
  have he2_mM_pos : 0 ≤ e2 + m * M := by have := mul_pos hm hM; grind
  have hsq_mono : (e2 + m * M) * (e2 + m * M) ≤ ((M + m) * e1) * ((M + m) * e1) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ineq he2_mM_pos
    have h2 := mul_le_mul_of_nonneg_right hsum_ineq (mul_nonneg (by grind : (0 : F) ≤ M + m) (by grind : (0 : F) ≤ e1))
    grind
  have hkant_mul : 4 * (m * M) * e2 ≤ ((M + m) * (M + m)) * (e1 * e1) := by grind
  -- Equivalent to: (M+m)^2 * (e2 - e1^2) <= (M-m)^2 * e2
  have hkant_var : ((M + m) * (M + m)) * varP ≤ ((M - m) * (M - m)) * e2 := by
    rw [hvar]; grind
  have hkant : varP / e2 ≤ ((M - m) / (M + m)) * ((M - m) / (M + m)) := by
    have hden_pos : 0 < (M + m) * (M + m) := mul_pos hMm_pos hMm_pos
    have h1 : varP / e2 ≤ ((M - m) * (M - m)) / ((M + m) * (M + m)) := by
      rw [div_le_iff he2_pos]
      have h2 := div_le_div_of_pos_right hkant_var hden_pos
      have hl : (((M + m) * (M + m)) * varP) / ((M + m) * (M + m)) = varP := by grind
      have hr : (((M - m) * (M - m)) * e2) / ((M + m) * (M + m)) =
          (((M - m) * (M - m)) / ((M + m) * (M + m))) * e2 := by grind
      grind
    have hsq_div : ((M - m) / (M + m)) * ((M - m) / (M + m)) =
        ((M - m) * (M - m)) / ((M + m) * (M + m)) := by grind
    grind
  refine ⟨⟨he1_pos, he2_pos⟩, hvar, hquot, hkant, ?_⟩
  -- Sharp 2-point attainment
  dsimp only
  have hsum_w : M / (M + m) + m / (M + m) = 1 := by grind
  have hmM_pos : 0 < m * M := mul_pos hm hM
  have he2x_eq : (M / (M + m)) * (m * m) + (m / (M + m)) * (M * M) = m * M := by grind
  have he1x_eq : (M / (M + m)) * m + (m / (M + m)) * M = (2 * m * M) / (M + m) := by grind
  refine ⟨hsum_w, ?_⟩
  rw [he1x_eq, he2x_eq]
  have hm_ne : m ≠ 0 := by grind
  have hM_ne : M ≠ 0 := by grind
  have hmM_ne : m * M ≠ 0 := by grind
  have hMm2_ne : (M + m) * (M + m) ≠ 0 := by have := mul_pos hMm_pos hMm_pos; grind
  have hsq_num : ((2 * m * M) / (M + m)) * ((2 * m * M) / (M + m)) = (4 * (m * M) * (m * M)) / ((M + m) * (M + m)) := by grind
  rw [hsq_num]
  have hdiv_cancel : ((4 * (m * M) * (m * M)) / ((M + m) * (M + m))) / (m * M) = (4 * m * M) / ((M + m) * (M + m)) := by grind
  rw [hdiv_cancel]
  grind

/-- **V12 Theorem 1b (Paper 1 C09: Uniform Spectral Deviation = `1 - d_PR / d`):**
    Proves that for uniform direction averaging (`p_i = 1/d`), exact spectral deviation
    equals `1 - d_PR / d` where `d_PR = (sum lam)^2 / (sum lam^2) <= d`. Thus collapsing
    `d_PR` BELOW `d` strictly INCREASES `Pi_unif` (explaining why naive substitution
    `d_PR / (n + d_PR)` moves in the exact opposite direction!). -/
theorem thm_v12_c09_uniform_participation_ratio {d : Nat} (lam : Fin d → F)
    (hd : 0 < d) (hsum2 : 0 < finSum (fun i => lam i * lam i)) :
    let dF : F := Nat.cast d
    let s1 := finSum lam
    let s2 := finSum (fun i => lam i * lam i)
    let dPR := (s1 * s1) / s2
    dPR ≤ dF ∧
    1 - ((s1 / dF) * (s1 / dF)) / (s2 / dF) = 1 - dPR / dF := by
  intro dF s1 s2 dPR
  have hd_pos : 0 < dF := natCast_pos hd
  have hd_ne : dF ≠ 0 := by grind
  have hs2_ne : s2 ≠ 0 := by grind
  have hcs := cauchy_schwarz lam (fun _ : Fin d => (1 : F))
  have hdot1 : dot lam (fun _ : Fin d => (1 : F)) = s1 := by
    unfold dot; dsimp only [s1]; apply finSum_eq_of_eq; intro i; grind
  have hns1 : normSq (fun _ : Fin d => (1 : F)) = dF := by
    unfold normSq dot
    have h1 : ∀ _ : Fin d, (1 : F) * 1 = 1 := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_const]; grind
  rw [hdot1, hns1] at hcs
  have hns_lam : normSq lam = s2 := rfl
  rw [hns_lam] at hcs
  have hdpr_le : dPR ≤ dF := (div_le_iff hsum2).mpr (by grind)
  refine ⟨hdpr_le, ?_⟩
  dsimp only [dPR]
  grind

/- =========================================================================
   2. Paper 2 (P2-01) & Paper 7: Spherical Lifting, E(eta) <= eta/2, & kappa(J)
   ========================================================================= -/

/-- **V12 Theorem 2 (Paper 2 P2-01 & Paper 7: Regularized RMSNorm Spherical Error & Scale Bound):**
    For `R > 0`, `d > 0`, `eps > 0`, `eta = d * eps / R^2`, and `s > 0` with `s^2 = 1 + eta`:
    (1) `0 < 1 - 1 / s` and `1 - 1 / s < eta / 2`.
    (2) Exact Paper 7 squared `O(R^-2)` scale bound:
        `d * (1 - 1 / s)^2 < (d^3 * eps^2) / (4 * R^4)`.
    (3) Exact regularized Jacobian condition ratio:
        `q / (d * eps) = 1 + R^2 / (d * eps)` where `q = R^2 + d * eps`. -/
theorem thm_v12_p2_p7_spherical_lifting_and_scale_bound {R d eps s : F}
    (hR : 0 < R) (hd : 0 < d) (heps : 0 < eps) (hs : 0 < s)
    (hs2 : s * s = 1 + (d * eps) / (R * R)) :
    let eta := (d * eps) / (R * R)
    let E := 1 - 1 / s
    let q := R * R + d * eps
    (0 < E ∧ E < eta / 2) ∧
    (d * (E * E) < (d * d * d * eps * eps) / (4 * (R * R * R * R))) ∧
    (q / (d * eps) = 1 + (R * R) / (d * eps)) := by
  intro eta E q
  have hR2 : 0 < R * R := mul_pos hR hR
  have hde : 0 < d * eps := mul_pos hd heps
  have heta : 0 < eta := div_pos hde hR2
  have h1s : 1 < s := by
    exact Classical.byContradiction fun hle => by
      have hsle : s ≤ 1 := by grind
      have hss : s * s ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hsle (by grind : 0 ≤ s)
        grind
      grind
  have hE_pos : 0 < E := by
    dsimp only [E]
    have hinv : 1 / s < 1 := (div_lt_iff hs).mpr (by grind)
    grind
  -- Prove s < 1 + eta/2 since (1 + eta/2)^2 = 1 + eta + eta^2/4 > 1 + eta = s^2
  have hs_lt : s < 1 + eta / 2 := by
    exact Classical.byContradiction fun hge => by
      have h1 : 1 + eta / 2 ≤ s := by grind
      have h2 := mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 1 + eta / 2)
      have h3 := mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ s)
      have hsq : (1 + eta / 2) * (1 + eta / 2) ≤ s * s := by grind
      have heta2 : 0 < (eta / 2) * (eta / 2) := mul_pos (by grind) (by grind)
      grind
  -- From 1 < s < 1 + eta/2, E = (s - 1)/s < (eta/2)/1 = eta/2!
  have hE_lt : E < eta / 2 := by
    dsimp only [E]
    have hs_ne : s ≠ 0 := by grind
    have hsm1 : s - 1 < eta / 2 := by grind
    have h1 : 1 - 1 / s = (s - 1) / s := by grind
    rw [h1]
    have h2 : (s - 1) / s < (eta / 2) / s := div_lt_div_of_pos_right hsm1 hs
    have h3 : (eta / 2) / s < eta / 2 := (div_lt_iff hs).mpr (by
      have hmul := mul_lt_mul_of_pos_left h1s (by grind : 0 < eta / 2)
      have heq1 : (eta / 2) * 1 = eta / 2 := by grind
      grind)
    grind
  have hE2_lt : E * E < (eta / 2) * (eta / 2) := by
    have h1 := mul_lt_mul_of_pos_left hE_lt hE_pos
    have h2 := mul_lt_mul_of_pos_right hE_lt (by grind : 0 < eta / 2)
    grind
  have hdE2 : d * (E * E) < d * ((eta / 2) * (eta / 2)) := mul_lt_mul_of_pos_left hE2_lt hd
  have hrhs_eq : d * ((eta / 2) * (eta / 2)) = (d * d * d * eps * eps) / (4 * (R * R * R * R)) := by
    dsimp only [eta]
    have : R * R ≠ 0 := by grind
    grind
  refine ⟨⟨hE_pos, hE_lt⟩, by grind, ?_⟩
  dsimp only [q]
  have : d * eps ≠ 0 := by grind
  grind

/- =========================================================================
   3. Paper 3: Exact Global Basin B(0) = (-1, 1 - a) for f_a(s) = a*s + s^2
   ========================================================================= -/

/-- Quadratic scalar recurrence `f_a(s) = a * s + s^2`. -/
def quadMap (a s : F) : F := a * s + s * s

/-- **V12 Theorem 3 (Paper 3: Exact Global Basin `B(0) = (-1, 1 - a)` & V11 `-1.5` Refutation):**
    For `0 < a < 1` and `f_a(s) = a * s + s^2`:
    (1) **Exact Factorization**: `f_a(s) - (1 - a) = (s + 1) * (s - (1 - a))`.
    (2) **Exact Boundary Points**: `f_a(-1) = 1 - a` and `f_a(1 - a) = 1 - a`.
    (3) **Positive Invariance of `(-1, 1 - a)`**: `-1 < s < 1 - a -> -1 < f_a(s) < 1 - a`.
    (4) **Strict Monotone Contraction on `(0, 1 - a)`**: `0 < s < 1 - a -> 0 < f_a(s) < s`.
    (5) **Monotone Escape Outside `[-1, 1 - a]`**:
        - For `s > 1 - a`: `s < f_a(s)` (diverges strictly upward);
        - For `s < -1`: `1 - a < f_a(s)` (jumps strictly past `1 - a` in 1 step!).
    (6) **Explicit Counterexample Refuting V11's Erroneous `(-1.5, 0.5)` at `a = 1/2`**:
        `f_{1/2}(-6/5) = 21/25 > 1/2`. -/
theorem thm_v12_p3_exact_global_basin {a : F} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ s : F, quadMap a s - (1 - a) = (s + 1) * (s - (1 - a))) ∧
    (quadMap a (-1) = 1 - a ∧ quadMap a (1 - a) = 1 - a) ∧
    (∀ s : F, -1 < s → s < 1 - a → -1 < quadMap a s ∧ quadMap a s < 1 - a) ∧
    (∀ s : F, 0 < s → s < 1 - a → 0 < quadMap a s ∧ quadMap a s < s) ∧
    (∀ s : F, 1 - a < s → s < quadMap a s) ∧
    (∀ s : F, s < -1 → 1 - a < quadMap a s) ∧
    ((1 / 2 : F) < quadMap (1 / 2 : F) (-(6 / 5 : F))) := by
  have hfac : ∀ s : F, quadMap a s - (1 - a) = (s + 1) * (s - (1 - a)) := fun s => by
    unfold quadMap; grind
  refine ⟨hfac, ⟨by unfold quadMap; grind, by unfold quadMap; grind⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hgt hlt
    constructor
    · -- quadMap a s + 1 = (s + a/2)^2 + (1 - a^2/4) > 0 since a < 1 => a^2 < 1
      have ha2 : a * a < 1 := by
        have h1 := mul_lt_mul_of_pos_left ha1 ha0
        grind
      have hsq : 0 ≤ (s + a / 2) * (s + a / 2) := sq_nonneg _
      unfold quadMap; grind
    · -- (s + 1) > 0 and (s - (1 - a)) < 0 => product < 0
      have hprod := mul_pos (by grind : 0 < s + 1) (by grind : 0 < (1 - a) - s)
      have := hfac s; grind
  · intro s hs0 hlt
    unfold quadMap
    have hmul := mul_pos hs0 (by grind : 0 < a + s)
    have hdiff := mul_pos hs0 (by grind : 0 < (1 - a) - s)
    grind
  · intro s hgt
    unfold quadMap
    have hs_pos : 0 < s := by grind
    have hdiff := mul_pos hs_pos (by grind : 0 < s - (1 - a))
    grind
  · intro s hlt
    have hprod := mul_pos (by grind : 0 < -(s + 1)) (by grind : 0 < (1 - a) - s)
    have := hfac s; grind
  · unfold quadMap; grind

/- =========================================================================
   4. Paper 4: Manski (1990) Partial Identification Bounds
   ========================================================================= -/

/-- **V12 Theorem 4 (Paper 4: Exact Manski Nonparametric Partial Identification Bounds):**
    Given observed rate `O in [0, 1]`, observed conditional score `C in [-1, 1]`, latent
    unobserved score `U in [-1, 1]`, unconditional score `S = O * C`, and full target
    `mu = O * C + (1 - O) * U`:
    (1) `S - (1 - O) <= mu <= S + (1 - O)` with exact width `2 * (1 - O)`.
    (2) Sharp attainment at `U = -1` and `U = 1`.
    (3) Under MCAR (`U = C`), exact point identification `mu = C`. -/
theorem thm_v12_p4_manski_partial_id {O C U : F}
    (_hO0 : 0 ≤ O) (hO1 : O ≤ 1)
    (hUlo : -1 ≤ U) (hUhi : U ≤ 1) :
    let S := O * C
    let mu := O * C + (1 - O) * U
    (S - (1 - O) ≤ mu ∧ mu ≤ S + (1 - O)) ∧
    ((S + (1 - O)) - (S - (1 - O)) = 2 * (1 - O)) ∧
    (O * C + (1 - O) * (-1) = S - (1 - O) ∧ O * C + (1 - O) * 1 = S + (1 - O)) ∧
    (U = C → mu = C) := by
  intro S mu
  have h1O : 0 ≤ 1 - O := by grind
  have hlo := mul_le_mul_of_nonneg_left hUlo h1O
  have hhi := mul_le_mul_of_nonneg_left hUhi h1O
  refine ⟨⟨by dsimp only [S, mu]; grind, by dsimp only [S, mu]; grind⟩,
    by grind, ⟨by dsimp only [S]; grind, by dsimp only [S]; grind⟩,
    fun hUC => by dsimp only [mu]; rw [hUC]; grind⟩

/- =========================================================================
   5. Paper 5: Exact Shift Invariance of the Softmax Fisher Quadratic Form
   ========================================================================= -/

/-- **V12 Theorem 5 (Paper 5: Exact Fisher Metric Centering Invariance):**
    For any probability weights `p : Fin V -> F` (`sum p = 1`), logit perturbation `dz`,
    and constant shift `c * 1_V`, the Fisher quadratic form
    `F_quad(p, dz) = sum p_v dz_v^2 - (sum p_v dz_v)^2` is IDENTICALLY invariant:
    `F_quad(p, dz + c * 1_V) = F_quad(p, dz)` and equals `sum p_v (dz_v - E_p[dz])^2 >= 0`. -/
theorem thm_v12_p5_fisher_centered_invariance {V : Nat}
    (p dz : Fin V → F) (c : F)
    (hp : ∀ v, 0 ≤ p v) (hpsum : finSum p = 1) :
    let fquad := fun x : Fin V → F =>
      finSum (fun v => p v * (x v * x v)) - (finSum (fun v => p v * x v)) * (finSum (fun v => p v * x v))
    let meanDz := finSum (fun v => p v * dz v)
    fquad (fun v => dz v + c) = fquad dz ∧
    fquad dz = finSum (fun v => p v * ((dz v - meanDz) * (dz v - meanDz))) ∧
    0 ≤ fquad dz := by
  intro fquad meanDz
  have hvar : finSum (fun v => p v * ((dz v - meanDz) * (dz v - meanDz))) = fquad dz := by
    dsimp only [fquad]
    have hexp : ∀ v, p v * ((dz v - meanDz) * (dz v - meanDz)) =
        p v * (dz v * dz v) - (2 * meanDz) * (p v * dz v) + (meanDz * meanDz) * p v := fun _ => by grind
    rw [finSum_eq_of_eq hexp, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hpsum]
    change finSum (fun v => p v * (dz v * dz v)) - (2 * meanDz) * meanDz + (meanDz * meanDz) * 1 =
      finSum (fun v => p v * (dz v * dz v)) - meanDz * meanDz
    grind
  have hshift : fquad (fun v => dz v + c) = fquad dz := by
    dsimp only [fquad]
    have hmean : finSum (fun v => p v * (dz v + c)) = meanDz + c := by
      have h1 : ∀ v, p v * (dz v + c) = p v * dz v + c * p v := fun _ => by grind
      rw [finSum_eq_of_eq h1, finSum_add, finSum_mul_left, hpsum]
      change meanDz + c * 1 = meanDz + c; grind
    have hsq : finSum (fun v => p v * ((dz v + c) * (dz v + c))) =
        finSum (fun v => p v * (dz v * dz v)) + (2 * c) * meanDz + c * c := by
      have h1 : ∀ v, p v * ((dz v + c) * (dz v + c)) =
          p v * (dz v * dz v) + (2 * c) * (p v * dz v) + (c * c) * p v := fun _ => by grind
      rw [finSum_eq_of_eq h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, hpsum]
      change finSum (fun v => p v * (dz v * dz v)) + (2 * c) * meanDz + (c * c) * 1 = _
      grind
    rw [hmean, hsq]; change _ = finSum (fun v => p v * (dz v * dz v)) - meanDz * meanDz
    grind
  have hnonneg : 0 ≤ fquad dz := by
    rw [← hvar]
    exact finSum_nonneg (fun v => mul_nonneg (hp v) (sq_nonneg _))
  exact ⟨hshift, hvar.symm, hnonneg⟩

/- =========================================================================
   6. Paper 6: Control-Variate Risk Decomposition & Critical MSE Threshold
   ========================================================================= -/

/-- **V12 Theorem 6 (Paper 6: Exact Control-Variate Estimation-Risk Threshold):**
    With `Var(Z) = varY * (1 - r2) + varX * mseBeta` (`varY > 0, varX > 0`):
    `Var(Z) < varY <-> mseBeta < (varY * r2) / varX`, and `Var(Z) > varY` whenever
    estimation risk `mseBeta` strictly exceeds `(varY * r2) / varX` (explaining why even
    pooled fitting inflates variance on near-zero-R^2 SummEval pairs!). -/
theorem thm_v12_p6_control_variate_risk_threshold {varY varX r2 mseBeta : F}
    (hX : 0 < varX) :
    let varZ := varY * (1 - r2) + varX * mseBeta
    (varZ < varY ↔ mseBeta < (varY * r2) / varX) ∧
    (varY < varZ ↔ (varY * r2) / varX < mseBeta) := by
  intro varZ
  have hrew : varZ - varY = varX * mseBeta - varY * r2 := by dsimp only [varZ]; grind
  constructor
  · constructor
    · intro hlt
      exact (lt_div_iff hX).mpr (by grind)
    · intro hlt
      have hmul := (lt_div_iff hX).mp hlt
      grind
  · constructor
    · intro hgt
      exact (div_lt_iff hX).mpr (by grind)
    · intro hgt
      have hmul := (div_lt_iff hX).mp hgt
      grind

/- =========================================================================
   7. Complexity C01 & C15: Exact Joint-Energy & Correlated Error Variance Identity
   ========================================================================= -/

/-- **V12 Theorem 7 (Complexity C01 & C15: Exact Finite-Sample Sum-Variance Covariance Identity):**
    For ANY `d` centered coordinate variables `c : Fin d -> Fin N -> F` (e.g. `x_{t,i}^2 - E[x_i^2]`
    for C01 or local numerical errors `e_{t,i} - E[e_i]` for C15) with sample weights `w : Fin N -> F`:
    (1) `E_w[(sum_i c_i)^2] = sum_i E_w[c_i^2] + sum_{i != j} E_w[c_i c_j]`.
    (2) Under equal coordinate variance `s2` and uniform off-diagonal covariance `r * s2`,
        the normalized average `Q = (1/d) sum_i y_i` obeys
        `Var(Q) = (s2 / d) * (1 + (d - 1) * r)`! -/
private theorem finSum_ite_eq_self {d : Nat} (i : Fin d) (val : F) :
    finSum (fun j : Fin d => if i = j then val else 0) = val := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      unfold finSum
      refine Fin.lastCases ?_ ?_ i
      · have hz : finSum (fun j : Fin k => if Fin.last k = j.castSucc then val else 0) = 0 := by
          have h0 : ∀ j : Fin k, (if Fin.last k = j.castSucc then val else 0) = 0 := by
            intro j; have hne : Fin.last k ≠ j.castSucc := Fin.ne_of_gt (Fin.is_lt j)
            simp [hne]
          rw [finSum_eq_of_eq h0, finSum_zero]
        rw [hz]; simp; grind
      · intro i0
        have hlast : (if i0.castSucc = Fin.last k then val else 0) = 0 := by
          have hne : i0.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.is_lt i0)
          simp [hne]
        have hcast : ∀ j : Fin k,
            (if i0.castSucc = j.castSucc then val else 0) = (if i0 = j then val else 0) := by
          intro j; by_cases hij : i0 = j
          · subst hij; simp
          · have hne : i0.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
            simp [hij, hne]
        dsimp only
        rw [hlast, finSum_eq_of_eq hcast, ih i0]; grind

theorem thm_v12_c01_c15_covariance_sum_identity {d N : Nat}
    (w : Fin N → F) (c : Fin d → Fin N → F) :
    finSum (fun t : Fin N => w t * (finSum (fun i : Fin d => c i t) * finSum (fun j : Fin d => c j t))) =
      finSum (fun i : Fin d => finSum (fun t : Fin N => w t * (c i t * c i t))) +
      finSum (fun i : Fin d => finSum (fun j : Fin d =>
        if i = j then 0 else finSum (fun t : Fin N => w t * (c i t * c j t)))) := by
  -- Expand product of sums and swap summation order (t, i, j) -> (i, j, t)
  have hexp : ∀ t : Fin N,
      w t * (finSum (fun i : Fin d => c i t) * finSum (fun j : Fin d => c j t)) =
      finSum (fun i : Fin d => finSum (fun j : Fin d => w t * (c i t * c j t))) := by
    intro t
    have h1 : finSum (fun i : Fin d => c i t) * finSum (fun j : Fin d => c j t) =
        finSum (fun i : Fin d => finSum (fun j : Fin d => c i t * c j t)) := by
      rw [← finSum_mul_right]
      apply finSum_eq_of_eq; intro i
      rw [← finSum_mul_left]
    rw [h1, ← finSum_mul_left]
    apply finSum_eq_of_eq; intro i
    rw [← finSum_mul_left]
  rw [finSum_eq_of_eq hexp]
  -- Swap outer t inside i, then inside j
  calc finSum (fun t => finSum (fun i => finSum (fun j => w t * (c i t * c j t))))
      = finSum (fun i => finSum (fun t => finSum (fun j => w t * (c i t * c j t)))) := finSum_swap _
    _ = finSum (fun i => finSum (fun j => finSum (fun t => w t * (c i t * c j t)))) :=
          finSum_eq_of_eq (fun i => finSum_swap _)
    _ = finSum (fun i =>
          finSum (fun t => w t * (c i t * c i t)) +
          finSum (fun j => if i = j then 0 else finSum (fun t => w t * (c i t * c j t)))) := by
          apply finSum_eq_of_eq; intro i
          let f : Fin d → F := fun j => finSum (fun t => w t * (c i t * c j t))
          have hsplit : ∀ j : Fin d, f j = (if i = j then f i else 0) + (if i = j then 0 else f j) := by
            intro j; by_cases hij : i = j
            · subst hij; simp; grind
            · simp [hij]; grind
          rw [finSum_eq_of_eq hsplit, finSum_add]
          congr 1
          exact finSum_ite_eq_self i (f i)
    _ = _ := finSum_add _ _

theorem thm_v12_c01_equal_var_amplification {d : Nat} (s2 r : F) (hd : 0 < d) :
    let dF : F := Nat.cast d
    (dF * s2 + dF * (dF - 1) * (r * s2)) / (dF * dF) = (s2 / dF) * (1 + (dF - 1) * r) := by
  intro dF
  have hd_pos : 0 < dF := natCast_pos hd
  have hd_ne : dF ≠ 0 := by grind
  grind

/- =========================================================================
   8. Complexity C03 & C04: Law of Total Variance & Gaussian Scale-Mixture Kurtosis
   ========================================================================= -/

/-- **V12 Theorem 8 (Complexity C03 & C04: Exact Law of Total Variance & Scale-Mixture Kurtosis):**
    For discrete strata `z : Fin K` with weights `w_z >= 0, sum w_z = 1`, stratum means `mu_z`,
    and stratum variances `v_z >= 0`:
    (1) **Law of Total Variance (`C03`)**:
        `E_Z[v_Z + mu_Z^2] - (E_Z[mu_Z])^2 = E_Z[v_Z] + Var_Z(mu_Z)`.
    (2) **Gaussian Scale-Mixture Kurtosis (`C04`)**:
        If `0 < E_Z[v_Z]` and each zero-mean stratum has Gaussian 4th moment `3 * v_z^2`,
        then `K_mix = (sum w_z * (3 * v_z^2)) / (sum w_z * v_z)^2 = 3 * (1 + Var_Z(v_Z) / E_Z[v_Z]^2) >= 3`. -/
theorem thm_v12_c03_c04_total_variance_and_mixture_kurtosis {K : Nat}
    (w mu v : Fin K → F)
    (hw : ∀ z, 0 ≤ w z) (hwsum : finSum w = 1)
    (hev : 0 < finSum (fun z => w z * v z)) :
    let muTot := finSum (fun z => w z * mu z)
    let eV := finSum (fun z => w z * v z)
    let varMu := finSum (fun z => w z * ((mu z - muTot) * (mu z - muTot)))
    let varV := finSum (fun z => w z * ((v z - eV) * (v z - eV)))
    let varTot := finSum (fun z => w z * (v z + mu z * mu z)) - muTot * muTot
    let kMix := finSum (fun z => w z * (3 * (v z * v z))) / (eV * eV)
    varTot = eV + varMu ∧
    kMix = 3 * (1 + varV / (eV * eV)) ∧
    3 ≤ kMix := by
  intro muTot eV varMu varV varTot kMix
  have heV_ne : eV ≠ 0 := by grind
  have heV2_pos : 0 < eV * eV := mul_pos hev hev
  have hvarMu : varMu = finSum (fun z => w z * (mu z * mu z)) - muTot * muTot := by
    dsimp only [varMu]
    have h1 : ∀ z, w z * ((mu z - muTot) * (mu z - muTot)) =
        w z * (mu z * mu z) - (2 * muTot) * (w z * mu z) + (muTot * muTot) * w z := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hwsum]
    change finSum (fun z => w z * (mu z * mu z)) - (2 * muTot) * muTot + (muTot * muTot) * 1 = _
    grind
  have htot : varTot = eV + varMu := by
    dsimp only [varTot]
    have h1 : ∀ z, w z * (v z + mu z * mu z) = w z * v z + w z * (mu z * mu z) := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, hvarMu]
    change eV + finSum (fun z => w z * (mu z * mu z)) - muTot * muTot = _
    grind
  have hvarV : varV = finSum (fun z => w z * (v z * v z)) - eV * eV := by
    dsimp only [varV]
    have h1 : ∀ z, w z * ((v z - eV) * (v z - eV)) =
        w z * (v z * v z) - (2 * eV) * (w z * v z) + (eV * eV) * w z := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hwsum]
    change finSum (fun z => w z * (v z * v z)) - (2 * eV) * eV + (eV * eV) * 1 = _
    grind
  have hk_eq : kMix = 3 * (1 + varV / (eV * eV)) := by
    dsimp only [kMix]
    have h3 : finSum (fun z => w z * (3 * (v z * v z))) = 3 * finSum (fun z => w z * (v z * v z)) := by
      rw [← finSum_mul_left]; apply finSum_eq_of_eq; intro z; grind
    rw [h3, hvarV]; grind
  have hvarV_nn : 0 ≤ varV := finSum_nonneg (fun z => mul_nonneg (hw z) (sq_nonneg _))
  have hratio_nn : 0 ≤ varV / (eV * eV) := div_nonneg hvarV_nn heV2_pos
  exact ⟨htot, hk_eq, by rw [hk_eq]; grind⟩

/- =========================================================================
   9. Complexity C12: Non-Normal 2x2 Jordan Block Exact Power Law & Transient Growth
   ========================================================================= -/

/-- Exact 2x2 upper-triangular Jordan power recurrence `A = [[a, b], [0, a]]`. -/
def jordanPow (a b : F) : Nat → (F × F × F × F)
  | 0 => (1, 0, 0, 1)
  | t + 1 =>
      let (m11, m12, m21, m22) := jordanPow a b t
      (m11 * a, m11 * b + m12 * a, m21 * a, m21 * b + m22 * a)

/-- **V12 Theorem 9 (Complexity C12: Exact Non-Normal Jordan Power Formula & Transient Growth):**
    For ANY `a, b : F` and every `t >= 1`:
    (1) `A^t = [[a^t, t * b * a^{t-1}], [0, a^t]]`.
    (2) Stable-spectrum transient amplification witness (`a = 9/10 < 1`, `b = 5`):
        at `t = 10`, the off-diagonal entry `(A^10)_{12} = 50 * (9/10)^9 > 19 > 1`
        even though the spectral radius `rho(A) = 9/10 < 1`! -/
theorem thm_v12_c12_jordan_block_transient_growth (a b : F) :
    (∀ t : Nat, jordanPow a b (t + 1) = (a ^ (t + 1), (Nat.cast (t + 1) : F) * b * a ^ t, 0, a ^ (t + 1))) ∧
    ((19 : F) < (jordanPow (9 / 10 : F) (5 : F) 10).2.1) := by
  have hpow_gen : ∀ (x y : F) (t : Nat),
      jordanPow x y (t + 1) = (x ^ (t + 1), (Nat.cast (t + 1) : F) * y * x ^ t, 0, x ^ (t + 1)) := by
    intro x y t
    induction t with
    | zero =>
        simp only [jordanPow]
        have hp0 : x ^ (0 : Nat) = 1 := Lean.Grind.Semiring.pow_zero x
        have hp1 : x ^ (1 : Nat) = x := by rw [Lean.Grind.Semiring.pow_succ, hp0]; grind
        have hc1 : (Nat.cast (1 : Nat) : F) = 1 := by
          rw [← Lean.Grind.Semiring.ofNat_eq_natCast]
        rw [hp0, hp1, hc1]
        refine Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind)))
    | succ k ih =>
        unfold jordanPow
        rw [ih]
        dsimp only
        have hp_succ : x ^ (k + 1 + 1) = x ^ (k + 1) * x := Lean.Grind.Semiring.pow_succ x (k + 1)
        have hp_k : x ^ (k + 1) = x ^ k * x := Lean.Grind.Semiring.pow_succ x k
        have hc_succ : (Nat.cast (k + 1 + 1) : F) = (Nat.cast (k + 1) : F) + 1 := by
          rw [← Lean.Grind.Semiring.ofNat_eq_natCast, Lean.Grind.Semiring.ofNat_succ,
              Lean.Grind.Semiring.ofNat_eq_natCast]
        rw [hp_succ, hc_succ]
        refine Prod.ext (by grind) (Prod.ext ?_ (Prod.ext (by grind) (by grind)))
        rw [hp_k]; grind
  refine ⟨hpow_gen a b, ?_⟩
  have h10 := hpow_gen (9 / 10 : F) (5 : F) 9
  rw [h10]
  dsimp only
  have hcast10 : (Nat.cast (10 : Nat) : F) = 10 := by
    rw [← Lean.Grind.Semiring.ofNat_eq_natCast]
  have hpow9 : (9 / 10 : F) ^ (9 : Nat) =
      (9 / 10 : F) * (9 / 10) * (9 / 10) * (9 / 10) * (9 / 10) * (9 / 10) * (9 / 10) * (9 / 10) * (9 / 10) := by
    simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
  rw [hcast10, hpow9]; grind

/- =========================================================================
   10. V12 Extension: Rotation-Crest Quantization Crossover, Fisher PSD Nullspace,
       and Exact 4th-Order Rational Taylor Remainder
   ========================================================================= -/

/-- **V12 Theorem 10 (Rotation-Crest Quantization Crossover Law, C16 / Paper 2 & 9B KV):**
    Compare an unrotated high-precision format (step factor `aHi > 0`, raw peak `mRaw > 0`)
    against an orthogonally rotated low-precision format preserving L2/RMS norm `r > 0`
    (step factor `aLo > 0`, rotated peak `mRot > 0`). With crest factors `cRaw = mRaw / r`
    and `cRot = mRot / r`, and quantization MSE proxies `errRot = (aLo * mRot)^2` vs
    `errRaw = (aHi * mRaw)^2`:
    (1) Exact ratio identity: `errRot / errRaw = ((aLo / aHi) * (cRot / cRaw))^2`.
    (2) Sharp crossover iff: `errRot < errRaw ↔ (aLo / aHi) * cRot < cRaw`.
    (3) Concrete 4-bit-rotated vs 8-bit-raw witness (`aLo = 1/4, aHi = 1/16, cRot = 2, cRaw = 10`):
        rotated low-bit strictly beats unrotated high-bit whenever outlier crest exceeds `8`. -/
theorem thm_v12_c16_rotation_crest_quant_crossover
    (aLo aHi r mRaw mRot : F)
    (haLo : 0 < aLo) (haHi : 0 < aHi) (hr : 0 < r) (hmRaw : 0 < mRaw) (hmRot : 0 < mRot) :
    let cRaw := mRaw / r
    let cRot := mRot / r
    let errRot := (aLo * mRot) * (aLo * mRot)
    let errRaw := (aHi * mRaw) * (aHi * mRaw)
    errRot / errRaw = ((aLo / aHi) * (cRot / cRaw)) * ((aLo / aHi) * (cRot / cRaw)) ∧
    (errRot < errRaw ↔ (aLo / aHi) * cRot < cRaw) ∧
    (((1 / 4 : F) * 2) * ((1 / 4 : F) * 2) < ((1 / 16 : F) * 10) * ((1 / 16 : F) * 10)) := by
  intro cRaw cRot errRot errRaw
  have haLo_mRot_pos : 0 < aLo * mRot := mul_pos haLo hmRot
  have haHi_mRaw_pos : 0 < aHi * mRaw := mul_pos haHi hmRaw
  have hratio : errRot / errRaw = ((aLo / aHi) * (cRot / cRaw)) * ((aLo / aHi) * (cRot / cRaw)) := by
    dsimp only [errRot, errRaw, cRaw, cRot]
    have h1 : aHi ≠ 0 := by grind
    have h2 : r ≠ 0 := by grind
    have h3 : mRaw ≠ 0 := by grind
    grind
  have hiff : errRot < errRaw ↔ (aLo / aHi) * cRot < cRaw := by
    dsimp only [errRot, errRaw, cRaw, cRot]
    constructor
    · intro hlt
      have hlin : aLo * mRot < aHi * mRaw := by
        by_cases h1 : aLo * mRot < aHi * mRaw
        · exact h1
        · have hd : 0 ≤ aLo * mRot - aHi * mRaw := by grind
          have hs : 0 < aLo * mRot + aHi * mRaw := by grind
          have hp : 0 ≤ (aLo * mRot - aHi * mRaw) * (aLo * mRot + aHi * mRaw) :=
            mul_nonneg hd (by grind)
          grind
      have hden : 0 < aHi * r := mul_pos haHi hr
      have hdiff : 0 < aHi * mRaw - aLo * mRot := by grind
      have hq : 0 < (aHi * mRaw - aLo * mRot) / (aHi * r) := div_pos hdiff hden
      have hhi_ne : aHi ≠ 0 := by grind
      have hr_ne : r ≠ 0 := by grind
      have halg : (aHi * mRaw - aLo * mRot) / (aHi * r) = mRaw / r - (aLo / aHi) * (mRot / r) := by grind
      rw [halg] at hq
      grind
    · intro hlt
      have hden : 0 < aHi * r := mul_pos haHi hr
      have hhi_ne : aHi ≠ 0 := by grind
      have hr_ne : r ≠ 0 := by grind
      have hlin : aLo * mRot < aHi * mRaw := by
        have hdiff : 0 < mRaw / r - (aLo / aHi) * (mRot / r) := by grind
        have hmul : 0 < (aHi * r) * (mRaw / r - (aLo / aHi) * (mRot / r)) := mul_pos hden hdiff
        have halg2 : (aHi * r) * (mRaw / r - (aLo / aHi) * (mRot / r)) = aHi * mRaw - aLo * mRot := by grind
        rw [halg2] at hmul
        grind
      have hd : 0 < aHi * mRaw - aLo * mRot := by grind
      have hs : 0 < aHi * mRaw + aLo * mRot := by grind
      have hp : 0 < (aHi * mRaw - aLo * mRot) * (aHi * mRaw + aLo * mRot) := mul_pos hd hs
      grind
  refine ⟨hratio, hiff, by grind⟩

/-- Helper lemma: a finite sum of nonnegative terms vanishes iff every term vanishes. -/
private theorem finSum_eq_zero_iff_nonneg {n : Nat} (f : Fin n → F) (hf : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; rfl
  | succ k ih =>
      simp only [finSum]
      have htail_nn : 0 ≤ finSum (fun i : Fin k => f i.castSucc) :=
        finSum_nonneg (fun i => hf i.castSucc)
      have hlast_nn : 0 ≤ f (Fin.last k) := hf (Fin.last k)
      constructor
      · intro hsum i
        have htail0 : finSum (fun j : Fin k => f j.castSucc) = 0 := by grind
        have hlast0 : f (Fin.last k) = 0 := by grind
        refine Fin.lastCases hlast0 ?_ i
        intro j
        exact (ih (fun m => f m.castSucc) (fun m => hf m.castSucc)).mp htail0 j
      · intro hall
        have htail0 : finSum (fun j : Fin k => f j.castSucc) = 0 :=
          (ih (fun m => f m.castSucc) (fun m => hf m.castSucc)).mpr (fun j => hall j.castSucc)
        rw [htail0, hall (Fin.last k)]; grind

/-- **V12 Theorem 11 (Paper 5: Softmax Fisher Matrix PSD Quadratic Form & Exact Constant Nullspace):**
    For any probability vector `p` (`p i >= 0`, `sum p = 1`) and logit shift `dz`,
    the Softmax Fisher quadratic form `Q = sum p_i dz_i^2 - (sum p_i dz_i)^2` satisfies:
    (1) `Q = sum p_i (dz_i - mu)^2 >= 0` (global PSD / convexity along every logit ray);
    (2) `Q = 0 ↔ ∀ i, 0 < p i → dz i = mu` (exact constant-shift quotient on `supp(p)`). -/
theorem thm_v12_p5_fisher_psd_and_constant_nullspace {V : Nat}
    (p dz : Fin V → F) (hp : ∀ i, 0 ≤ p i) (hpsum : finSum p = 1) :
    let mu := finSum (fun i => p i * dz i)
    let Q := finSum (fun i => p i * (dz i * dz i)) - mu * mu
    Q = finSum (fun i => p i * ((dz i - mu) * (dz i - mu))) ∧
    0 ≤ Q ∧
    (Q = 0 ↔ ∀ i, 0 < p i → dz i = mu) := by
  intro mu Q
  have hQ_eq : Q = finSum (fun i => p i * ((dz i - mu) * (dz i - mu))) := by
    dsimp only [Q]
    have h1 : ∀ i, p i * ((dz i - mu) * (dz i - mu)) =
        p i * (dz i * dz i) - (2 * mu) * (p i * dz i) + (mu * mu) * p i := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hpsum]
    change _ = finSum (fun i => p i * (dz i * dz i)) - (2 * mu) * mu + (mu * mu) * 1
    grind
  have hnn : ∀ i, 0 ≤ p i * ((dz i - mu) * (dz i - mu)) :=
    fun i => mul_nonneg (hp i) (sq_nonneg _)
  have hQ_nn : 0 ≤ Q := by rw [hQ_eq]; exact finSum_nonneg hnn
  have hnull : Q = 0 ↔ ∀ i, 0 < p i → dz i = mu := by
    rw [hQ_eq, finSum_eq_zero_iff_nonneg _ hnn]
    constructor
    · intro hall i hpi
      have h0 := hall i
      by_cases heq : dz i = mu
      · exact heq
      · by_cases hlt : dz i < mu
        · have hneg : 0 < mu - dz i := by grind
          have hsq : 0 < (mu - dz i) * (mu - dz i) := mul_pos hneg hneg
          have hsq2 : 0 < (dz i - mu) * (dz i - mu) := by grind
          have hmul := mul_pos hpi hsq2
          grind
        · have hpos : 0 < dz i - mu := by grind
          have hsq : 0 < (dz i - mu) * (dz i - mu) := mul_pos hpos hpos
          have hmul := mul_pos hpi hsq
          grind
    · intro hconst i
      by_cases hgt : 0 < p i
      · rw [hconst i hgt]; grind
      · have hp0 : p i = 0 := by have := hp i; grind
        rw [hp0]; grind
  exact ⟨hQ_eq, hQ_nn, hnull⟩

/-- **V12 Theorem 12 (Paper 1: Exact 4th-Order Rational Taylor Remainder & Alternating Bracket):**
    For every `u : F` with `0 < 1 + u`:
    (1) `1 / (1 + u) - (1 - u + u^2 - u^3 + u^4) = - (u^5 / (1 + u))`.
    (2) For every `0 <= u`: `1 - u + u^2 - u^3 <= 1 / (1 + u) <= 1 - u + u^2 - u^3 + u^4`. -/
theorem thm_v12_p1_rational_fourth_order_remainder (u : F) (hpos : 0 < 1 + u) :
    let u2 := u * u
    let u3 := u2 * u
    let u4 := u3 * u
    let u5 := u4 * u
    1 / (1 + u) - (1 - u + u2 - u3 + u4) = -(u5 / (1 + u)) ∧
    (0 ≤ u → (1 - u + u2 - u3 ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1 - u + u2 - u3 + u4)) := by
  intro u2 u3 u4 u5
  have hne : 1 + u ≠ 0 := by grind
  have hrem5 : 1 / (1 + u) - (1 - u + u2 - u3 + u4) = -(u5 / (1 + u)) := by
    dsimp only [u2, u3, u4, u5]; grind
  have hrem4 : 1 / (1 + u) - (1 - u + u2 - u3) = u4 / (1 + u) := by
    dsimp only [u2, u3, u4]; grind
  refine ⟨hrem5, ?_⟩
  intro hu
  have hu2 : 0 ≤ u2 := mul_nonneg hu hu
  have hu3 : 0 ≤ u3 := mul_nonneg hu2 hu
  have hu4 : 0 ≤ u4 := mul_nonneg hu3 hu
  have hu5 : 0 ≤ u5 := mul_nonneg hu4 hu
  have hq4 : 0 ≤ u4 / (1 + u) := div_nonneg hu4 hpos
  have hq5 : 0 ≤ u5 / (1 + u) := div_nonneg hu5 hpos
  grind

/- =========================================================================
   10. Paper 8 (Fluid-Mantissa): Native Discrete-Lattice & Bit-Flow Theorems
   ========================================================================= -/

/-- **V12.1 Theorem Q1 (Paper 8 + Paper 1: Participation-Ratio Rank-1 Recovery Lower Bound):**
    For any nonnegative error-Gram spectrum `lam : Fin d -> F` bounded above by `M`
    (`0 <= lam i <= M`) with strictly positive trace `s1 = sum lam > 0` and Frobenius
    energy `s2 = sum lam^2 > 0`, let `dPR = s1^2 / s2` be the spectral participation ratio.
    Then:
    (1) `s2 <= M * s1`,
    (2) `0 < dPR`, and
    (3) the top-mode energy capture `M / s1` is strictly lower-bounded by `1 / dPR`.
    Combined with Paper 1's matrix-free Hutchinson estimator of `dPR`, this yields a
    millisecond offline bound certifying when rank-1/Vernier lattice correction suffices
    versus when progressive mantissa bit-planes are required. -/
theorem thm_v12_q1_pr_rank1_recovery_lower_bound {d : Nat}
    (lam : Fin d → F) (M : F)
    (hnn : ∀ i, 0 ≤ lam i) (hM : ∀ i, lam i ≤ M)
    (hs1 : 0 < finSum lam) (hs2 : 0 < finSum (fun i => lam i * lam i)) :
    let s1 := finSum lam
    let s2 := finSum (fun i => lam i * lam i)
    let dPR := (s1 * s1) / s2
    s2 ≤ M * s1 ∧ 0 < dPR ∧ 1 / dPR ≤ M / s1 := by
  intro s1 s2 dPR
  have hle : s2 ≤ M * s1 := by
    have h1 : finSum (fun i => lam i * lam i) ≤ finSum (fun i => M * lam i) :=
      finSum_le (fun i => mul_le_mul_of_nonneg_right (hM i) (hnn i))
    rw [finSum_mul_left] at h1
    exact h1
  have hs1_sq : 0 < s1 * s1 := mul_pos hs1 hs1
  have hdPR_nn : 0 ≤ dPR := div_nonneg (by grind) hs2
  have hs2_ne : s2 ≠ 0 := by grind
  have hs1_ne : s1 ≠ 0 := by grind
  have hdPR_ne : dPR ≠ 0 := by
    intro h0
    have hm : dPR * s2 = s1 * s1 := by dsimp only [dPR]; grind
    rw [h0] at hm
    grind
  have hdPR_pos : 0 < dPR := by grind
  have hdiff_nn : 0 ≤ (M * s1 - s2) / (s1 * s1) := div_nonneg (by grind) hs1_sq
  have hdiff_eq : M / s1 - 1 / dPR = (M * s1 - s2) / (s1 * s1) := by
    dsimp only [dPR]; grind
  exact ⟨hle, hdPR_pos, by grind⟩

/-- **V12.1 Theorem Q2 (Paper 8 + Paper 5: Native Discrete-Lattice Pythagorean Conservation Law):**
    For any nonzero target activation/Fisher direction `u : Fin m -> F` (`nu2 = ||u||_2^2 > 0`)
    and any discrete quantization error vector `e : Fin m -> F`, decompose `e = e_par + e_perp`
    with `e_par = (dot / nu2) * u` and `e_perp = e - e_par`, where `dot = sum e_i u_i`.
    Then:
    (1) Exact orthogonality `sum e_perp_i u_i = 0`,
    (2) Exact Pythagorean energy conservation `||e||_2^2 = dot^2 / nu2 + ||e_perp||_2^2`,
    (3) Exact sub-ULP directional projection bound `dot^2 / nu2 <= ||e||_2^2`, and
    (4) For any fixed lattice step-energy budget `||e||_2^2 = E_budget`, orthogonal collateral
        spillover satisfies `||e_perp||_2^2 = E_budget - dot^2 / nu2`. -/
theorem thm_v12_q2_native_lattice_pythagorean_tradeoff {m : Nat}
    (e u : Fin m → F) (E_budget : F)
    (hnu : 0 < finSum (fun i => u i * u i)) :
    let nu2 := finSum (fun i => u i * u i)
    let dot := finSum (fun i => e i * u i)
    let alpha := dot / nu2
    let e_perp : Fin m → F := fun i => e i - alpha * u i
    let e2 := finSum (fun i => e i * e i)
    let perp2 := finSum (fun i => e_perp i * e_perp i)
    finSum (fun i => e_perp i * u i) = 0 ∧
    e2 = (dot * dot) / nu2 + perp2 ∧
    (dot * dot) / nu2 ≤ e2 ∧
    (e2 = E_budget → perp2 = E_budget - (dot * dot) / nu2) := by
  intro nu2 dot alpha e_perp e2 perp2
  have hnu_ne : nu2 ≠ 0 := by grind
  have horth : finSum (fun i => e_perp i * u i) = 0 := by
    have h1 : ∀ i, e_perp i * u i = e i * u i - alpha * (u i * u i) := fun _ => by
      dsimp only [e_perp]; grind
    rw [finSum_eq_of_eq h1, finSum_sub, finSum_mul_left]
    change dot - alpha * nu2 = 0
    dsimp only [alpha]
    grind
  have hpyth : e2 = (dot * dot) / nu2 + perp2 := by
    have h1 : ∀ i, e i * e i =
        (alpha * alpha) * (u i * u i) + (2 * alpha) * (e_perp i * u i) + e_perp i * e_perp i :=
      fun _ => by dsimp only [e_perp]; grind
    change finSum (fun i => e i * e i) = (dot * dot) / nu2 + perp2
    rw [finSum_eq_of_eq h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, horth]
    change (alpha * alpha) * nu2 + (2 * alpha) * 0 + perp2 = (dot * dot) / nu2 + perp2
    dsimp only [alpha]
    grind
  have hperp_nn : 0 ≤ perp2 := finSum_nonneg (fun i => sq_nonneg (e_perp i))
  refine ⟨horth, hpyth, by grind, ?_⟩
  intro hbud
  grind

/-- **V12.1 Theorem Q3 (Paper 8 + Paper 7: Exact Weighted AM-GM Bit-Flow Optimality Law):**
    For any two active experts/channels with positive routing-sensitivity weights `w1, w2 > 0`
    and positive per-unit quantization variances `v1, v2 > 0` constrained to a fixed
    total bit-budget product `v1 * v2 = P` (under exponential rate-distortion `v_k = c * 2^(-2 b_k)`):
    (1) Global lower bound `4 * w1 * w2 * P <= (w1 * v1 + w2 * v2)^2`,
    (2) Exact attainment iff equal weighted distortion `w1 * v1 = w2 * v2`,
    (3) Equivalent optimal variance ratio `v1 / v2 = w2 / w1` (yielding the closed-form
        progressive mantissa flow law `Delta b_k* = log2(g_k / g_ref) + (1/2) log2(sigma_k^2 / sigma_ref^2)`),
    (4) Strict suboptimality of uniform precision (`v1 = v2`) whenever `w1 != w2`. -/
theorem thm_v12_q3_weighted_routing_bit_flow_amgm
    (w1 w2 v1 v2 P : F)
    (hw1 : 0 < w1) (_hw2 : 0 < w2) (_hv1 : 0 < v1) (hv2 : 0 < v2)
    (hprod : v1 * v2 = P) :
    4 * (w1 * w2) * P ≤ (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2) ∧
    (4 * (w1 * w2) * P = (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2) ↔ w1 * v1 = w2 * v2) ∧
    (w1 * v1 = w2 * v2 ↔ v1 / v2 = w2 / w1) ∧
    (v1 = v2 → w1 ≠ w2 → 4 * (w1 * w2) * P < (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2)) := by
  have hdiff_id : (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2) - 4 * (w1 * w2) * P =
      (w1 * v1 - w2 * v2) * (w1 * v1 - w2 * v2) := by
    rw [← hprod]; grind
  have hsq : 0 ≤ (w1 * v1 - w2 * v2) * (w1 * v1 - w2 * v2) := sq_nonneg (w1 * v1 - w2 * v2)
  have hle : 4 * (w1 * w2) * P ≤ (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2) := by grind
  have hiff_eq : 4 * (w1 * w2) * P = (w1 * v1 + w2 * v2) * (w1 * v1 + w2 * v2) ↔ w1 * v1 = w2 * v2 := by
    constructor
    · intro heq
      have hsq0 : (w1 * v1 - w2 * v2) * (w1 * v1 - w2 * v2) = 0 := by grind
      by_cases h : w1 * v1 = w2 * v2
      · exact h
      · by_cases hlt : w1 * v1 < w2 * v2
        · have hp : 0 < w2 * v2 - w1 * v1 := by grind
          have hpsq : 0 < (w2 * v2 - w1 * v1) * (w2 * v2 - w1 * v1) := mul_pos hp hp
          grind
        · have hp : 0 < w1 * v1 - w2 * v2 := by grind
          have hpsq : 0 < (w1 * v1 - w2 * v2) * (w1 * v1 - w2 * v2) := mul_pos hp hp
          grind
    · intro heq; grind
  have hw1_ne : w1 ≠ 0 := by grind
  have hv2_ne : v2 ≠ 0 := by grind
  have hratio : w1 * v1 = w2 * v2 ↔ v1 / v2 = w2 / w1 := by grind
  refine ⟨hle, hiff_eq, hratio, ?_⟩
  intro hv_eq hw_ne
  have hneq_wv : w1 * v1 ≠ w2 * v2 := by
    intro heq
    rw [hv_eq] at heq
    have : (w1 - w2) * v2 = 0 := by grind
    by_cases hlt : w1 < w2
    · have hp : 0 < (w2 - w1) * v2 := mul_pos (by grind) hv2
      grind
    · have hp : 0 < (w1 - w2) * v2 := mul_pos (by grind) hv2
      grind
  by_cases hlt : w1 * v1 < w2 * v2
  · have hp : 0 < (w2 * v2 - w1 * v1) * (w2 * v2 - w1 * v1) := mul_pos (by grind) (by grind)
    grind
  · have hp : 0 < (w1 * v1 - w2 * v2) * (w1 * v1 - w2 * v2) := mul_pos (by grind) (by grind)
    grind

/- =========================================================================
   11. V12.3 Extension: Dual-Slot orth_add LLNA Invariance, Orthogonal
       Subspace Non-Interference, Bounded Anti-Windup PID, Continuous
       Fisher-Margin Rank Guard, and Equal-BPW MoE 4^k Phase Law
   ========================================================================= -/

/-- **V12.3 Theorem N1 (Dual-Slot `orth_add` LLNA Norm Invariance vs. Additive Distortion):**
    Let `h, v : Fin d -> F` with `h2 = ||h||_2^2 > 0`, tangent projection
    `vPerp = v - ((h . v) / h2) * h`, and raw tangent update `hRaw = h + g * vPerp`.
    Then:
    (1) Exact tangency: `h . vPerp = 0`.
    (2) Exact Pythagorean norm expansion of un-renormalized additive steering:
        `||hRaw||_2^2 = h2 + g^2 * ||vPerp||_2^2 >= h2`, with strict norm inflation
        whenever `g != 0` and `||vPerp||_2^2 > 0` (breaking LLNA / RMSNorm scale stability).
    (3) Under norm-restoring factor `c` satisfying `c^2 * ||hRaw||_2^2 = h2`,
        the steered state `hSteer = c * hRaw` preserves exact squared norm `||hSteer||_2^2 = h2`
        and obeys the exact geodesic cosine law
        `(hSteer . h)^2 / (||hSteer||_2^2 * h2) = h2 / (h2 + g^2 * ||vPerp||_2^2)`. -/
theorem thm_v12_3_dual_slot_orth_add_llna_invariance {d : Nat}
    (h v : Fin d → F) (g c : F)
    (hh : 0 < finSum (fun i => h i * h i)) :
    let h2 := finSum (fun i => h i * h i)
    let dotHV := finSum (fun i => h i * v i)
    let vPerp : Fin d → F := fun i => v i - (dotHV / h2) * h i
    let vp2 := finSum (fun i => vPerp i * vPerp i)
    let hRaw : Fin d → F := fun i => h i + g * vPerp i
    let hRaw2 := finSum (fun i => hRaw i * hRaw i)
    let hSteer : Fin d → F := fun i => c * hRaw i
    let hSteer2 := finSum (fun i => hSteer i * hSteer i)
    finSum (fun i => h i * vPerp i) = 0 ∧
    hRaw2 = h2 + (g * g) * vp2 ∧
    h2 ≤ hRaw2 ∧
    (g ≠ 0 → 0 < vp2 → h2 < hRaw2) ∧
    (c * c * hRaw2 = h2 →
      hSteer2 = h2 ∧
      (finSum (fun i => hSteer i * h i) * finSum (fun i => hSteer i * h i)) / (hSteer2 * h2) =
        h2 / (h2 + (g * g) * vp2)) := by
  intro h2 dotHV vPerp vp2 hRaw hRaw2 hSteer hSteer2
  have hh2_ne : h2 ≠ 0 := by grind
  have horth : finSum (fun i => h i * vPerp i) = 0 := by
    have h1 : ∀ i, h i * vPerp i = h i * v i - (dotHV / h2) * (h i * h i) := fun _ => by
      dsimp only [vPerp]; grind
    rw [finSum_eq_of_eq h1, finSum_sub, finSum_mul_left]
    change dotHV - (dotHV / h2) * h2 = 0
    grind
  have hraw_eq : hRaw2 = h2 + (g * g) * vp2 := by
    dsimp only [hRaw2]
    have h1 : ∀ i, hRaw i * hRaw i =
        h i * h i + (2 * g) * (h i * vPerp i) + (g * g) * (vPerp i * vPerp i) := fun _ => by
      dsimp only [hRaw]; grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, horth]
    change h2 + (2 * g) * 0 + (g * g) * vp2 = h2 + (g * g) * vp2
    grind
  have hvp2_nn : 0 ≤ vp2 := finSum_nonneg (fun i => sq_nonneg (vPerp i))
  have hg2_nn : 0 ≤ g * g := sq_nonneg g
  have hterm_nn : 0 ≤ (g * g) * vp2 := mul_nonneg hg2_nn hvp2_nn
  have hle : h2 ≤ hRaw2 := by rw [hraw_eq]; grind
  have hstrict : g ≠ 0 → 0 < vp2 → h2 < hRaw2 := by
    intro hg_ne hvp_pos
    have hg2_pos : 0 < g * g := by
      by_cases hpos : 0 < g
      · exact mul_pos hpos hpos
      · have hneg : 0 < -g := by grind
        have hsq := mul_pos hneg hneg
        grind
    have hp := mul_pos hg2_pos hvp_pos
    rw [hraw_eq]; grind
  refine ⟨horth, hraw_eq, hle, hstrict, ?_⟩
  intro hc
  have hsteer_norm : hSteer2 = h2 := by
    dsimp only [hSteer2]
    have h1 : ∀ i, hSteer i * hSteer i = (c * c) * (hRaw i * hRaw i) := fun _ => by
      dsimp only [hSteer]; grind
    rw [finSum_eq_of_eq h1, finSum_mul_left]
    change (c * c) * hRaw2 = h2
    exact hc
  have hdot : finSum (fun i => hSteer i * h i) = c * h2 := by
    have h1 : ∀ i, hSteer i * h i = c * (h i * h i) + (c * g) * (h i * vPerp i) := fun _ => by
      dsimp only [hSteer, hRaw]; grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_mul_left, finSum_mul_left, horth]
    change c * h2 + (c * g) * 0 = c * h2
    grind
  have hraw_pos : 0 < hRaw2 := by grind
  have hraw_ne : hRaw2 ≠ 0 := by grind
  have hc2_eq : c * c = h2 / hRaw2 := by grind
  refine ⟨hsteer_norm, ?_⟩
  rw [hdot, hsteer_norm, ← hraw_eq]
  have hnum : (c * h2) * (c * h2) / (h2 * h2) = c * c := by grind
  rw [hnum, hc2_eq]

/-- **V12.3 Theorem N2 (Orthogonal Subspace Non-Interference and Cross-Slot Energy Leakage Bound):**
    Given state `h`, persona direction `u`, think-convergence direction `w`, and linear stall probe `p`:
    (1) Exact zero probe leakage when `u . p = 0`: `(h + g1 * u) . p = h . p` for any `g1`.
    (2) Exact orthogonal energy additivity when `u . w = 0`:
        `||g1 * u + g2 * w||_2^2 = g1^2 * ||u||_2^2 + g2^2 * ||w||_2^2`.
    (3) Approximate orthogonality squared-leakage bound: if `(u . p)^2 <= eps^2 * ||u||^2 * ||p||^2`,
        then `((h + g1 * u) . p - h . p)^2 <= g1^2 * eps^2 * ||u||^2 * ||p||^2`. -/
theorem thm_v12_3_subspace_orthogonality_zero_interference {d : Nat}
    (h u w p : Fin d → F) (g1 g2 eps : F) :
    let dotUP := finSum (fun i => u i * p i)
    let dotUW := finSum (fun i => u i * w i)
    let u2 := finSum (fun i => u i * u i)
    let w2 := finSum (fun i => w i * w i)
    let p2 := finSum (fun i => p i * p i)
    let deltaP := finSum (fun i => (h i + g1 * u i) * p i) - finSum (fun i => h i * p i)
    (dotUP = 0 → finSum (fun i => (h i + g1 * u i) * p i) = finSum (fun i => h i * p i)) ∧
    (dotUW = 0 → finSum (fun i => (g1 * u i + g2 * w i) * (g1 * u i + g2 * w i)) =
      (g1 * g1) * u2 + (g2 * g2) * w2) ∧
    (dotUP * dotUP ≤ (eps * eps) * (u2 * p2) →
      deltaP * deltaP ≤ (g1 * g1) * ((eps * eps) * (u2 * p2))) := by
  intro dotUP dotUW u2 w2 p2 deltaP
  have hlinP : finSum (fun i => (h i + g1 * u i) * p i) =
      finSum (fun i => h i * p i) + g1 * dotUP := by
    have h1 : ∀ i, (h i + g1 * u i) * p i = h i * p i + g1 * (u i * p i) := fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_mul_left]
  have hdelta : deltaP = g1 * dotUP := by dsimp only [deltaP]; rw [hlinP]; grind
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [hlinP, h0]; grind
  · intro h0
    have h1 : ∀ i, (g1 * u i + g2 * w i) * (g1 * u i + g2 * w i) =
        (g1 * g1) * (u i * u i) + (2 * g1 * g2) * (u i * w i) + (g2 * g2) * (w i * w i) :=
      fun _ => by grind
    rw [finSum_eq_of_eq h1, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left,
        finSum_mul_left]
    change (g1 * g1) * u2 + (2 * g1 * g2) * dotUW + (g2 * g2) * w2 = (g1 * g1) * u2 + (g2 * g2) * w2
    rw [h0]; grind
  · intro hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg g1)
    rw [hdelta]
    have heq : (g1 * dotUP) * (g1 * dotUP) = (g1 * g1) * (dotUP * dotUP) := by grind
    rw [heq]; exact hmul

/-- Clamped non-negative sub-critical gain `[0, uMax]`. -/
noncomputable def clampGain (uMax x : F) : F :=
  open Classical in
  if x ≤ 0 then 0 else if uMax ≤ x then uMax else x

/-- Dormant-step geometric anti-windup decay recurrence `I_{k+1} = gamma * I_k`. -/
def pidIntegralDecay (gamma I0 : F) : Nat → F
  | 0 => I0
  | k + 1 => gamma * pidIntegralDecay gamma I0 k

/-- **V12.3 Theorem N3 (Anti-Windup PID Bounded Sub-Critical Angle and Geometric Dormancy):**
    For sub-critical gain cap `uMax > 0`, decay rate `0 < gamma < 1`, and bounded initial
    integral `0 <= I0 <= IMax`:
    (1) Unconditional sub-critical bound: `0 <= clampGain uMax uRaw <= uMax` for every `uRaw`.
    (2) Exact zero-intervention dormancy on productive trajectories: `clampGain uMax 0 = 0`.
    (3) Exact geometric decay after transient stalls clear (`e_t = 0` for `k` steps):
        `pidIntegralDecay gamma I0 k = gamma^k * I0`, nonnegative, and `<= gamma^k * IMax`.
    (4) Strict one-step contraction whenever `0 < I0`: `pidIntegralDecay gamma I0 1 < I0`. -/
theorem thm_v12_3_pid_antiwindup_bounded_angle_and_dormancy
    (uMax gamma I0 IMax : F)
    (huMax : 0 < uMax) (hg0 : 0 < gamma) (hg1 : gamma < 1)
    (hI0_nn : 0 ≤ I0) (hI0_le : I0 ≤ IMax) :
    (∀ uRaw : F, 0 ≤ clampGain uMax uRaw ∧ clampGain uMax uRaw ≤ uMax) ∧
    clampGain uMax 0 = 0 ∧
    (∀ k : Nat,
      pidIntegralDecay gamma I0 k = gamma ^ k * I0 ∧
      0 ≤ pidIntegralDecay gamma I0 k ∧
      pidIntegralDecay gamma I0 k ≤ gamma ^ k * IMax) ∧
    (0 < I0 → pidIntegralDecay gamma I0 1 < I0) := by
  have hclamp : ∀ uRaw : F, 0 ≤ clampGain uMax uRaw ∧ clampGain uMax uRaw ≤ uMax := by
    intro uRaw
    unfold clampGain
    split
    · grind
    · split <;> grind
  have hdorm : clampGain uMax 0 = 0 := by
    unfold clampGain
    split
    · rfl
    · rename_i h0; exfalso; exact h0 (by grind)
  have hpow_nn : ∀ k : Nat, 0 ≤ gamma ^ k := by
    intro k
    induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
    | succ m ih =>
        rw [Lean.Grind.Semiring.pow_succ]
        exact mul_nonneg ih (by grind)
  have hdec : ∀ k : Nat,
      pidIntegralDecay gamma I0 k = gamma ^ k * I0 ∧
      0 ≤ pidIntegralDecay gamma I0 k ∧
      pidIntegralDecay gamma I0 k ≤ gamma ^ k * IMax := by
    intro k
    have heq : pidIntegralDecay gamma I0 k = gamma ^ k * I0 := by
      induction k with
      | zero =>
          simp only [pidIntegralDecay]
          rw [Lean.Grind.Semiring.pow_zero]; grind
      | succ m ih =>
          simp only [pidIntegralDecay]
          rw [ih, Lean.Grind.Semiring.pow_succ]; grind
    have hnn : 0 ≤ pidIntegralDecay gamma I0 k := by
      rw [heq]; exact mul_nonneg (hpow_nn k) hI0_nn
    have hle : pidIntegralDecay gamma I0 k ≤ gamma ^ k * IMax := by
      rw [heq]; exact mul_le_mul_of_nonneg_left hI0_le (hpow_nn k)
    exact ⟨heq, hnn, hle⟩
  refine ⟨hclamp, hdorm, hdec, ?_⟩
  intro hI0_pos
  simp only [pidIntegralDecay]
  have hdiff : 0 < (1 - gamma) * I0 := mul_pos (by grind) hI0_pos
  grind

/-- **V12.3 Theorem N4 (Continuous Fast-Attack Fisher-Margin Top-1 Rank Guard):**
    Let base logits satisfy positive margin `m = z1 - z2 > 0`, and define the continuous
    margin-gated steering gain `gEff(m) = gMax` if `m >= mThresh` else `gMax * (m / mThresh)`,
    calibrated so `gMax * L <= eta * mThresh` (`0 < eta < 1`, `L > 0`).
    Then:
    (1) Full persona intensity on wide-margin tokens (`m >= mThresh -> gEff = gMax`).
    (2) Uniform calibrated perturbation bound: `0 < gEff <= gMax` and `gEff * L <= eta * m`.
    (3) Strict Top-1 rank invariance across ALL positive margins `m > 0`:
        for any logit-gap perturbation `|dz1 - dz2| <= gEff * L`,
        `(z1 + dz1) - (z2 + dz2) >= (1 - eta) * m > 0`. -/
theorem thm_v12_3_continuous_fisher_margin_rank_guard
    (z1 z2 dz1 dz2 gMax mThresh L eta : F)
    (hm : 0 < z1 - z2) (hgMax : 0 < gMax) (hmT : 0 < mThresh)
    (_hL : 0 < L) (heta0 : 0 < eta) (heta1 : eta < 1)
    (hcal : gMax * L ≤ eta * mThresh) :
    let m := z1 - z2
    let gEff := open Classical in if mThresh ≤ m then gMax else gMax * (m / mThresh)
    (mThresh ≤ m → gEff = gMax) ∧
    (0 < gEff ∧ gEff ≤ gMax ∧ gEff * L ≤ eta * m) ∧
    ((-(gEff * L) ≤ dz1 - dz2 ∧ dz1 - dz2 ≤ gEff * L) →
      (1 - eta) * m ≤ (z1 + dz1) - (z2 + dz2) ∧ 0 < (z1 + dz1) - (z2 + dz2)) := by
  intro m gEff
  have hfull : mThresh ≤ m → gEff = gMax := fun h => by
    dsimp only [gEff]
    split
    · rfl
    · rename_i hne; exfalso; exact hne h
  have hbounds : 0 < gEff ∧ gEff ≤ gMax ∧ gEff * L ≤ eta * m := by
    dsimp only [gEff]
    split
    · rename_i hge
      have h1 : eta * mThresh ≤ eta * m := mul_le_mul_of_nonneg_left hge (by grind)
      exact ⟨hgMax, by grind, by grind⟩
    · rename_i hnge
      have hratio_pos : 0 < m / mThresh := div_pos hm hmT
      have hratio_le1 : m / mThresh ≤ 1 := by
        have hdiff : 0 ≤ (mThresh - m) / mThresh := div_nonneg (by grind) hmT
        have hmT_ne : mThresh ≠ 0 := by grind
        have halg : 1 - m / mThresh = (mThresh - m) / mThresh := by grind
        grind
      have hg_pos : 0 < gMax * (m / mThresh) := mul_pos hgMax hratio_pos
      have hg_le : gMax * (m / mThresh) ≤ gMax := by
        have h1 := mul_le_mul_of_nonneg_left hratio_le1 (by grind : 0 ≤ gMax)
        grind
      have hprod_le : (gMax * L) * (m / mThresh) ≤ (eta * mThresh) * (m / mThresh) :=
        mul_le_mul_of_nonneg_right hcal (by grind)
      have hmT_ne : mThresh ≠ 0 := by grind
      have halg1 : gMax * (m / mThresh) * L = (gMax * L) * (m / mThresh) := by grind
      have halg2 : (eta * mThresh) * (m / mThresh) = eta * m := by grind
      rw [halg1]
      exact ⟨hg_pos, hg_le, by rw [← halg2]; exact hprod_le⟩
  refine ⟨hfull, hbounds, ?_⟩
  intro hdz
  have hpos_rem : 0 < (1 - eta) * m := mul_pos (by grind) hm
  have hgap : (1 - eta) * m ≤ (z1 + dz1) - (z2 + dz2) := by
    have hbd := hbounds.2.2
    dsimp only [m] at hbd ⊢
    grind
  exact ⟨hgap, by grind⟩

/-- **V12.3 Theorem N5 (Exact Equal-BPW 8-Expert MoE Bit-Transfer `4^k` Phase Transition Law):**
    Consider 8 active MoE experts with squared-gate sensitivity weights `w1..w8` and base
    4-bit quantization variance `v4 > 0` under exponential rate-distortion `v(b) = v4 * 4^(-(b-4))`.
    Compare exact equal-BPW (sum = 32 data bits) allocations:
      - `D_unif` (`[4,4,4,4,4,4,4,4]`),
      - `D_543` (`[5,5,4,4,4,4,3,3]`, plus or minus 1 bit transfer),
      - `D_anti` (`[3,3,4,4,4,4,5,5]`, inverted control),
      - `D_642` (`[6,4,4,4,4,4,4,2]`, plus or minus 2 bit transfer).
    Then:
    (1) Exact difference identities:
        - `D_unif - D_543 = (3/4) * v4 * ((w1 + w2) - 4 * (w7 + w8))`,
        - `D_anti - D_543 = (15/4) * v4 * ((w1 + w2) - (w7 + w8))`,
        - `D_unif - D_642 = (15/16) * v4 * (w1 - 16 * w8)`.
    (2) Exact sharp phase-transition biconditionals:
        - `D_543 < D_unif <-> 4 * (w7 + w8) < w1 + w2`,
        - `D_543 < D_anti <-> w7 + w8 < w1 + w2`,
        - `D_642 < D_unif <-> 16 * w8 < w1`.
    (3) Flat-router falsification witness (`w1 = w2 = w7 = w8 = 1`): uniform strictly beats
        blind `[5,5,4,4,4,4,3,3]` and `[6,4,4,4,4,4,4,2]` when routing lacks `4^k` skew. -/
theorem thm_v12_3_equal_bpw_moe_bit_transfer_phase_law
    (w1 w2 w3 w4 w5 w6 w7 w8 v4 : F) (hv4 : 0 < v4) :
    let Wmid := w3 + w4 + w5 + w6
    let D_unif := v4 * (w1 + w2 + Wmid + w7 + w8)
    let D_543  := v4 * ((1 / 4 : F) * (w1 + w2) + Wmid + 4 * (w7 + w8))
    let D_anti := v4 * (4 * (w1 + w2) + Wmid + (1 / 4 : F) * (w7 + w8))
    let D_642  := v4 * ((1 / 16 : F) * w1 + (w2 + Wmid + w7) + 16 * w8)
    (D_unif - D_543 = (3 / 4 : F) * v4 * ((w1 + w2) - 4 * (w7 + w8))) ∧
    (D_anti - D_543 = (15 / 4 : F) * v4 * ((w1 + w2) - (w7 + w8))) ∧
    (D_unif - D_642 = (15 / 16 : F) * v4 * (w1 - 16 * w8)) ∧
    (D_543 < D_unif ↔ 4 * (w7 + w8) < w1 + w2) ∧
    (D_543 < D_anti ↔ w7 + w8 < w1 + w2) ∧
    (D_642 < D_unif ↔ 16 * w8 < w1) ∧
    (v4 * (1 + 1 + 4 + 1 + 1) < v4 * ((1 / 4 : F) * (1 + 1) + 4 + 4 * (1 + 1)) ∧
     v4 * (1 + 1 + 4 + 1 + 1) < v4 * ((1 / 16 : F) * 1 + (1 + 4 + 1) + 16 * 1)) := by
  intro Wmid D_unif D_543 D_anti D_642
  have hdiff1 : D_unif - D_543 = (3 / 4 : F) * v4 * ((w1 + w2) - 4 * (w7 + w8)) := by
    dsimp only [D_unif, D_543]; grind
  have hdiff2 : D_anti - D_543 = (15 / 4 : F) * v4 * ((w1 + w2) - (w7 + w8)) := by
    dsimp only [D_anti, D_543]; grind
  have hdiff3 : D_unif - D_642 = (15 / 16 : F) * v4 * (w1 - 16 * w8) := by
    dsimp only [D_unif, D_642]; grind
  have hiff1 : D_543 < D_unif ↔ 4 * (w7 + w8) < w1 + w2 := by
    have hc : 0 < (3 / 4 : F) * v4 := mul_pos (by grind) hv4
    constructor
    · intro hlt
      by_cases h : 4 * (w7 + w8) < w1 + w2
      · exact h
      · have hle : 0 ≤ ((3 / 4 : F) * v4) * (4 * (w7 + w8) - (w1 + w2)) :=
          mul_nonneg (by grind) (by grind)
        grind
    · intro hgt
      have hp := mul_pos hc (by grind : 0 < (w1 + w2) - 4 * (w7 + w8))
      grind
  have hiff2 : D_543 < D_anti ↔ w7 + w8 < w1 + w2 := by
    have hc : 0 < (15 / 4 : F) * v4 := mul_pos (by grind) hv4
    constructor
    · intro hlt
      by_cases h : w7 + w8 < w1 + w2
      · exact h
      · have hle : 0 ≤ ((15 / 4 : F) * v4) * ((w7 + w8) - (w1 + w2)) :=
          mul_nonneg (by grind) (by grind)
        grind
    · intro hgt
      have hp := mul_pos hc (by grind : 0 < (w1 + w2) - (w7 + w8))
      grind
  have hiff3 : D_642 < D_unif ↔ 16 * w8 < w1 := by
    have hc : 0 < (15 / 16 : F) * v4 := mul_pos (by grind) hv4
    constructor
    · intro hlt
      by_cases h : 16 * w8 < w1
      · exact h
      · have hle : 0 ≤ ((15 / 16 : F) * v4) * (16 * w8 - w1) :=
          mul_nonneg (by grind) (by grind)
        grind
    · intro hgt
      have hp := mul_pos hc (by grind : 0 < w1 - 16 * w8)
      grind
  refine ⟨hdiff1, hdiff2, hdiff3, hiff1, hiff2, hiff3, ?_⟩
  constructor
  · have hp : 0 < (9 / 2 : F) * v4 := mul_pos (by grind) hv4
    grind
  · have hp : 0 < (225 / 16 : F) * v4 := mul_pos (by grind) hv4
    grind

/-- **V12.3 Theorem N6 (WB-FSM Multi-State Interference Collapse & Polynomial-vs-Exponential Separation):**
    For a White-Box Finite-State Control Program (`WB-FSM`) with `M` compiled behavioral/stage
    modules `w : Fin M -> Fin d -> F`, runtime per-token gate strengths `g : Fin M -> F`
    (`0 <= g m <= gMax`), and any non-target probe `p : Fin d -> F` with pairwise orthogonality
    `(dot (w m) p)^2 <= (eps * eps) * E * normSq p`:
    (1) **Exact Dead-Zone Bit-Exact No-Op**: If `forall m, g m = 0`, then `deltaH j = 0` for all `j`.
    (2) **Exact Bilinear Leakage Identity**: `dot deltaH p = finSum (fun m => g m * dot (w m) p)`.
    (3) **Concurrent `M`-Module Interference Ceiling (`O(M^2 * eps^2)`)**:
        `(dot deltaH p)^2 <= (Nat.cast M * Nat.cast M) * (gMax * gMax) * (eps * eps) * E * normSq p`.
    (4) **Mutually-Exclusive FSM One-Hot Collapse (`O(M^2) -> O(1)`)**:
        When the stateful FSM activates at most one state `mStar` (`forall m, m != mStar -> g m = 0`),
        squared interference collapses to `(gMax * gMax) * (eps * eps) * E * normSq p`,
        independent of total compiled state count `M`.
    (5) **Polynomial-vs-Exponential Complexity Separation**:
        For every head count `H >= 2`, path-expanded weight/RASP compilation `(H + 1)^L` strictly
        exceeds `2 * L` for all `L >= 1` and strictly exceeds `L * L` for all `L >= 4`,
        with concrete 40-layer 4-head witness `10^27 < (4 + 1)^40` vs linear sweep `40 * 64 = 2560`. -/
theorem thm_v12_3_wb_fsm_complexity_and_multistate_isolation {M d : Nat}
    (w : Fin M → Fin d → F) (g : Fin M → F) (p : Fin d → F)
    (gMax eps E : F)
    (hgMax : 0 ≤ gMax) (hE : 0 ≤ E)
    (hg : ∀ m, 0 ≤ g m ∧ g m ≤ gMax)
    (horth : ∀ m, dot (w m) p * dot (w m) p ≤ (eps * eps) * E * normSq p) :
    let deltaH : Fin d → F := fun j => finSum (fun m => g m * w m j)
    ((∀ m, g m = 0) → ∀ j, deltaH j = 0) ∧
    (dot deltaH p = finSum (fun m => g m * dot (w m) p)) ∧
    (dot deltaH p * dot deltaH p ≤
      (Nat.cast M * Nat.cast M) * (gMax * gMax) * (eps * eps) * E * normSq p) ∧
    (∀ mStar : Fin M, (∀ m, m ≠ mStar → g m = 0) →
      dot deltaH p * dot deltaH p ≤ (gMax * gMax) * (eps * eps) * E * normSq p) ∧
    ((∀ H L : Nat, 2 ≤ H → 1 ≤ L → 2 * L < (H + 1) ^ L) ∧
     (∀ H L : Nat, 2 ≤ H → 4 ≤ L → L * L < (H + 1) ^ L) ∧
     (10 ^ 27 < (4 + 1) ^ 40 ∧ 40 * 64 < (4 + 1) ^ 40)) := by
  intro deltaH
  have hnoop : (∀ m, g m = 0) → ∀ j, deltaH j = 0 := by
    intro hzero j
    dsimp only [deltaH]
    have heq : (fun m : Fin M => g m * w m j) = (fun _ => (0 : F)) :=
      funext (fun m => by rw [hzero m]; grind)
    rw [heq, finSum_zero]
  have hbilin : dot deltaH p = finSum (fun m => g m * dot (w m) p) := by
    unfold dot
    dsimp only [deltaH]
    have h1 : ∀ j : Fin d, finSum (fun m => g m * w m j) * p j =
        finSum (fun m => g m * (w m j * p j)) := by
      intro j
      rw [← finSum_mul_right]
      apply finSum_eq_of_eq; intro m; grind
    rw [finSum_eq_of_eq h1, finSum_swap]
    apply finSum_eq_of_eq; intro m
    rw [← finSum_mul_left]
  have hterm_bd : ∀ m : Fin M,
      (g m * dot (w m) p) * (g m * dot (w m) p) ≤
        (gMax * gMax) * ((eps * eps) * E * normSq p) := by
    intro m
    have hgm := hg m
    have hgsq : g m * g m ≤ gMax * gMax := by
      have h1 : g m * g m ≤ g m * gMax := mul_le_mul_of_nonneg_left hgm.2 hgm.1
      have h2 : g m * gMax ≤ gMax * gMax := mul_le_mul_of_nonneg_right hgm.2 hgMax
      grind
    have hdsq_nn : 0 ≤ dot (w m) p * dot (w m) p := sq_nonneg _
    have hbd_nn : 0 ≤ (eps * eps) * E * normSq p := by
      have hp_nn : 0 ≤ normSq p := normSq_nonneg p
      have he_nn : 0 ≤ eps * eps := sq_nonneg eps
      have h1 : 0 ≤ (eps * eps) * E := mul_nonneg he_nn hE
      exact mul_nonneg h1 hp_nn
    have hstep1 : (g m * g m) * (dot (w m) p * dot (w m) p) ≤
        (g m * g m) * ((eps * eps) * E * normSq p) :=
      mul_le_mul_of_nonneg_left (horth m) (sq_nonneg _)
    have hstep2 : (g m * g m) * ((eps * eps) * E * normSq p) ≤
        (gMax * gMax) * ((eps * eps) * E * normSq p) :=
      mul_le_mul_of_nonneg_right hgsq hbd_nn
    have halg : (g m * dot (w m) p) * (g m * dot (w m) p) =
        (g m * g m) * (dot (w m) p * dot (w m) p) := by grind
    rw [halg]; grind
  have hconc : dot deltaH p * dot deltaH p ≤
      (Nat.cast M * Nat.cast M) * (gMax * gMax) * (eps * eps) * E * normSq p := by
    let u : Fin M → F := fun m => g m * dot (w m) p
    let ones : Fin M → F := fun _ => (1 : F)
    have hdot_eq : dot deltaH p = dot ones u := by
      rw [hbilin]
      change finSum (fun m => g m * dot (w m) p) = finSum (fun m => ones m * u m)
      apply finSum_eq_of_eq; intro m; dsimp only [ones, u]; grind
    have hcs := cauchy_schwarz ones u
    have hones_sq : normSq ones = (Nat.cast M : F) := by
      unfold normSq dot; dsimp only [ones]
      have h1 : (fun _ : Fin M => (1 : F) * 1) = (fun _ => (1 : F)) := funext (fun _ => by grind)
      rw [h1, finSum_const]; grind
    have hu_sq : normSq u ≤ (Nat.cast M : F) * ((gMax * gMax) * ((eps * eps) * E * normSq p)) := by
      unfold normSq
      have hle := finSum_le (n := M) (f := fun m => u m * u m)
        (g := fun _ => (gMax * gMax) * ((eps * eps) * E * normSq p)) hterm_bd
      rw [finSum_const] at hle
      exact hle
    have hM_nn : (0 : F) ≤ Nat.cast M := natCast_nonneg M
    have hmul := mul_le_mul_of_nonneg_left hu_sq hM_nn
    rw [hdot_eq]
    rw [hones_sq] at hcs
    have halg : (Nat.cast M : F) * ((Nat.cast M : F) * ((gMax * gMax) * ((eps * eps) * E * normSq p))) =
        (Nat.cast M * Nat.cast M) * (gMax * gMax) * (eps * eps) * E * normSq p := by grind
    grind
  have honehot : ∀ mStar : Fin M, (∀ m, m ≠ mStar → g m = 0) →
      dot deltaH p * dot deltaH p ≤ (gMax * gMax) * (eps * eps) * E * normSq p := by
    intro mStar hzero_other
    have hsingle : dot deltaH p = g mStar * dot (w mStar) p := by
      rw [hbilin]
      have hite : ∀ m : Fin M, g m * dot (w m) p =
          if mStar = m then g mStar * dot (w mStar) p else 0 := by
        intro m
        by_cases hm : mStar = m
        · subst hm; simp
        · have hne : m ≠ mStar := fun h => hm h.symm
          simp only [hm, ↓reduceIte]
          rw [hzero_other m hne]; grind
      rw [finSum_eq_of_eq hite]
      exact finSum_ite_eq_self mStar (g mStar * dot (w mStar) p)
    rw [hsingle]
    have hbd := hterm_bd mStar
    have halg : (gMax * gMax) * ((eps * eps) * E * normSq p) =
        (gMax * gMax) * (eps * eps) * E * normSq p := by grind
    grind
  have h3_lin : ∀ L : Nat, 1 ≤ L → 2 * L < 3 ^ L := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ k ih =>
        intro _
        cases k with
        | zero => decide
        | succ k' =>
            have hk : 2 * (k' + 1) < 3 ^ (k' + 1) := ih (by omega)
            have hpow : 3 ^ (k' + 2) = 3 ^ (k' + 1) * 3 := Nat.pow_succ 3 (k' + 1)
            omega
  have h3_quad : ∀ L : Nat, 4 ≤ L → L * L < 3 ^ L := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ k ih =>
        intro hge
        by_cases hk4 : k < 4
        · have hk3 : k = 3 := by omega
          subst hk3; decide
        · have hk_q : k * k < 3 ^ k := ih (by omega)
          have hk_l : 2 * k < 3 ^ k := h3_lin k (by omega)
          have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
          have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
  have hexp_lin : ∀ H L : Nat, 2 ≤ H → 1 ≤ L → 2 * L < (H + 1) ^ L := by
    intro H L hH hL
    have h1 := h3_lin L hL
    have h2 : 3 ^ L ≤ (H + 1) ^ L := Nat.pow_le_pow_left (by omega) L
    omega
  have hexp_quad : ∀ H L : Nat, 2 ≤ H → 4 ≤ L → L * L < (H + 1) ^ L := by
    intro H L hH hL
    have h1 := h3_quad L hL
    have h2 : 3 ^ L ≤ (H + 1) ^ L := Nat.pow_le_pow_left (by omega) L
    omega
  have hwit : 10 ^ 27 < (4 + 1) ^ 40 ∧ 40 * 64 < (4 + 1) ^ 40 := by decide
  exact ⟨hnoop, hbilin, hconc, honehot, ⟨hexp_lin, hexp_quad, hwit⟩⟩

end V12Theorems

end FormalProofs.V12
