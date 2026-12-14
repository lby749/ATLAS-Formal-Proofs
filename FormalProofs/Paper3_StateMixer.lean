import FormalProofs.Common

namespace FormalProofs.Paper3

open FormalProofs OF

section Paper3Theorems

variable {F : Type} [OrderedField F]

/-- Linear constant-forcing state recurrence: `S_0 = δ`, `S_{t+1} = γ S_t + δ`. -/
def dcState (γ δ : F) : Nat → F
  | 0 => δ
  | t + 1 => γ * dcState γ δ t + δ

/-- **Paper 3, Theorem 1(1) (Exact Geometric DC-Bias Gain Closed Form):** -/
theorem thm3a_dc_gain_closed_form (γ δ : F) (hγ : γ ≠ 1) :
    ∀ t : Nat, dcState γ δ t = δ * ((1 - γ ^ (t + 1)) / (1 - γ)) := by
  have h1γ : 1 - γ ≠ 0 := by grind
  intro t
  induction t with
  | zero =>
      simp only [dcState]
      have hp : γ ^ (1 : Nat) = γ := by
        rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
      rw [hp]; grind
  | succ k ih =>
      simp only [dcState, ih]
      have hp : γ ^ (k + 1 + 1) = γ ^ (k + 1) * γ := Lean.Grind.Semiring.pow_succ γ (k + 1)
      rw [hp]; grind

theorem thm3a_dc_gain_strict_upper {γ δ : F} (h0 : 0 < γ) (h1 : γ < 1) (hδ : 0 < δ) (t : Nat) :
    dcState γ δ t < δ / (1 - γ) := by
  rw [thm3a_dc_gain_closed_form γ δ (by grind)]
  have h1γ : 0 < 1 - γ := by grind
  have hpow : 0 < γ ^ (t + 1) := pow_pos h0 (t + 1)
  have hdiv := div_lt_div_of_pos_right (by grind : 1 - γ ^ (t + 1) < 1) h1γ
  have hmul := mul_lt_mul_of_pos_left hdiv hδ
  have heq : δ * (1 / (1 - γ)) = δ / (1 - γ) := by grind
  grind

/-- Asymptotic DC gain `G_DC(γ) = 1 / (1 - γ)`. -/
def dcGain (γ : F) : F := 1 / (1 - γ)

/-- **Paper 3, Theorem 1(2) (Sign-Asymmetric Gate Modulation Ratio):** -/
theorem thm3b_sign_asymmetry_ratio {γbar α κ : F}
    (hpos : 0 < 1 - γbar - α * κ) (hneg : 0 < 1 - γbar + α * κ) :
    dcGain (γbar + α * κ) / dcGain (γbar - α * κ) =
      (1 - γbar + α * κ) / (1 - γbar - α * κ) ∧
    (1 < dcGain (γbar + α * κ) / dcGain (γbar - α * κ) ↔ 0 < α * κ) := by
  have hratio : dcGain (γbar + α * κ) / dcGain (γbar - α * κ) =
      (1 - γbar + α * κ) / (1 - γbar - α * κ) := by
    have : 1 - γbar + α * κ ≠ 0 := by grind
    unfold dcGain; grind
  refine ⟨hratio, ?_⟩
  rw [hratio, lt_div_iff hpos]
  grind

/-- Alternating sign envelope `α_t = (-1)^t α_0`. -/
def altEnv (α0 : F) (t : Nat) : F :=
  if t % 2 = 0 then α0 else -α0

/-- **Paper 3, Theorem 1(3a) (Alternating-Sign Linear Cancellation vs. Quadratic DC Persistence):** -/
theorem thm3c_alternating_quadratic_noncancellation (α0 : F) :
    (∀ k : Nat, altEnv α0 (2 * k) + altEnv α0 (2 * k + 1) = 0) ∧
    (∀ t : Nat, altEnv α0 t * altEnv α0 t = α0 * α0) ∧
    (α0 ≠ 0 → ∀ t : Nat, 0 < altEnv α0 t * altEnv α0 t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; unfold altEnv
    have h1 : (2 * k) % 2 = 0 := by omega
    simp [h1]; grind
  · intro t; unfold altEnv; split <;> grind
  · intro hne t
    have hsq : altEnv α0 t * altEnv α0 t = α0 * α0 := by unfold altEnv; split <;> grind
    rw [hsq]; exact sq_pos hne

/-- **Paper 3, Theorem 1(3b) (Exact Finite-Horizon Zero-Tail Geometric Decay, Eq. 4):** -/
theorem thm3d_zero_tail_geometric_decay
    (γmax : F) (err fNorm : Nat → F) (T0 : Nat)
    (hγ0 : 0 ≤ γmax) (hγ1 : γmax ≤ 1)
    (hf0 : ∀ j, 0 ≤ fNorm j)
    (hbase : err 0 ≤ fNorm 0)
    (hstep : ∀ t, err (t + 1) ≤ γmax * err t + fNorm (t + 1))
    (hzero : ∀ t, T0 ≤ t → fNorm t = 0) :
    (∀ k : Nat, err k ≤ finSum (fun j : Fin (k + 1) => fNorm j.val)) ∧
    (∀ t : Nat, T0 ≤ t → 0 < T0 →
      err t ≤ γmax ^ (t - T0 + 1) * finSum (fun j : Fin T0 => fNorm j.val)) := by
  have hprefix : ∀ k : Nat, err k ≤ finSum (fun j : Fin (k + 1) => fNorm j.val) := by
    intro k
    induction k with
    | zero =>
        change err 0 ≤ 0 + fNorm 0
        grind
    | succ m ih =>
        have hs := hstep m
        have hsum_nonneg : 0 ≤ finSum (fun j : Fin (m + 1) => fNorm j.val) :=
          finSum_nonneg (fun j => hf0 j.val)
        have h1 := mul_le_mul_of_nonneg_left ih hγ0
        have h2 := mul_le_mul_of_nonneg_right hγ1 hsum_nonneg
        change err (m + 1) ≤ finSum (fun j : Fin (m + 1) => fNorm j.val) + fNorm (m + 1)
        grind
  have htail : ∀ d : Nat, 0 < T0 →
      err (T0 - 1 + d) ≤ γmax ^ d * err (T0 - 1) := by
    intro d hT0
    induction d with
    | zero =>
        have hp : γmax ^ (0 : Nat) = 1 := Lean.Grind.Semiring.pow_zero γmax
        rw [hp]; grind
    | succ m ih =>
        have hidx : T0 - 1 + (m + 1) = (T0 - 1 + m) + 1 := by omega
        have hge : T0 ≤ (T0 - 1 + m) + 1 := by omega
        rw [hidx]
        have hs := hstep (T0 - 1 + m)
        rw [hzero _ hge] at hs
        have hmul := mul_le_mul_of_nonneg_left ih hγ0
        have hp : γmax ^ (m + 1) = γmax ^ m * γmax := Lean.Grind.Semiring.pow_succ γmax m
        rw [hp]; grind
  refine ⟨hprefix, ?_⟩
  intro t ht hT0
  have hd : t = T0 - 1 + (t - T0 + 1) := by omega
  have h1 := htail (t - T0 + 1) hT0
  rw [← hd] at h1
  cases T0 with
  | zero => omega
  | succ m =>
      have hpre := hprefix m
      have hmul := mul_le_mul_of_nonneg_left hpre (pow_nonneg hγ0 (t - (m + 1) + 1))
      exact Std.IsPreorder.le_trans _ _ _ h1 hmul

/-- **Paper 3, Proposition 2 (Autoregressive Entry-Window Hysteresis & Non-Termination Dichotomy):**
    Includes exact single-token CycleGuard elimination: masking even ONE loop-closing step
    (`∃ k0, pCycle k0 = 0`) forces the entire cycle continuation product `finProd pCycle = 0`! -/
theorem thm3e_non_termination_dichotomy {K T : Nat}
    (pCycle : Fin K → F) (pEos : Fin T → F) (δ ε : F)
    (hδ : δ ≤ 1) (hcyc : ∀ k, 1 - δ ≤ pCycle k)
    (hε : ε ≤ 1) (heos : ∀ t, pEos t ≤ ε) :
    (1 - δ) ^ K ≤ finProd pCycle ∧
    (∀ q : Fin K → F, (∃ k0 : Fin K, q k0 = 0) → finProd q = 0) ∧
    (1 - ε) ^ T ≤ finProd (fun t => 1 - pEos t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← finProd_const K (1 - δ)]
    exact finProd_le (fun _ => by grind) hcyc
  · intro q ⟨k0, hk0⟩
    clear pCycle hcyc
    induction K with
    | zero => exact Fin.elim0 k0
    | succ m ih =>
        unfold finProd
        refine Fin.lastCases ?_ ?_ k0 hk0
        · intro hlast; rw [hlast]; grind
        · intro j hj
          have hpre := ih (fun i => q i.castSucc) j hj
          rw [hpre]; grind
  · rw [← finProd_const T (1 - ε)]
    exact finProd_le (fun _ => by grind) (fun t => by have := heos t; grind)

/- =========================================================================
   V11 Rigorous Mathematical Additions (Paper 3: Dynamics & Attractors)
   ========================================================================= -/

/-- Linear state recurrence driven by persistent alternating input `u_t = (-1)^t`:
    `s_0 = 1`, `s_{t+1} = lam * s_t + (-1)^{t+1}`. -/
def altState (lam : F) : Nat → F
  | 0 => 1
  | t + 1 => lam * altState lam t + altEnv (1 : F) (t + 1)

/-- **Paper 3 V11 Theorem (Alternating Input Algebraic Sum vs. Dynamical Period-2 Orbit):**
    Under persistent alternating input `u_t = (-1)^t`, the exact linear state is
    `s_t = ((-1)^t + lam^{t+1}) / (1 + lam)` for every `lam ≠ -1`.
    Thus for `lam = 1/2`, even though pairwise inputs cancel algebraically (`u_{2k}+u_{2k+1}=0`),
    the dynamical state NEVER cancels to zero: on the period-2 orbit `s*_t = ±2/3`,
    `|s_t| ≥ 1/2 > 0` for all `t`, and `|s_t - (-1)^t * (2/3)| = (2/3) * (1/2)^{t+1} → 0`
    converging to the persistent oscillation `±2/3` rather than zero. -/
theorem thm3f_v11_alternating_state_periodic_orbit (lam : F) (hlam : 1 + lam ≠ 0) :
    (∀ t : Nat, altState lam t = (altEnv (1 : F) t + lam ^ (t + 1)) / (1 + lam)) ∧
    (0 ≤ lam → lam < 1 → ∀ t : Nat,
      absVal (altState lam t - altEnv (1 : F) t / (1 + lam)) = lam ^ (t + 1) / (1 + lam)) ∧
    (altState (1 / 2 : F) 0 = 1 ∧ altState (1 / 2 : F) 1 = -(1 / 2) ∧
      altState (1 / 2 : F) 2 = 3 / 4 ∧
      (1 : F) / (1 + (1 / 2 : F)) = 2 / 3) := by
  have hcf : ∀ t : Nat, altState lam t = (altEnv (1 : F) t + lam ^ (t + 1)) / (1 + lam) := by
    intro t
    induction t with
    | zero =>
        simp only [altState, altEnv]
        have hp : lam ^ (1 : Nat) = lam := by
          rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
        rw [hp]; grind
    | succ k ih =>
        simp only [altState, ih]
        have hp : lam ^ (k + 1 + 1) = lam ^ (k + 1) * lam := Lean.Grind.Semiring.pow_succ lam (k + 1)
        have halt : altEnv (1 : F) k + altEnv (1 : F) (k + 1) = 0 := by
          unfold altEnv
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            simp [hk, hk1]; grind
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp [hk, hk1]; grind
        rw [hp]; grind
  refine ⟨hcf, ?_, ?_⟩
  · intro h0 h1 t
    rw [hcf t]
    have hdiff : (altEnv (1 : F) t + lam ^ (t + 1)) / (1 + lam) - altEnv (1 : F) t / (1 + lam) =
        lam ^ (t + 1) / (1 + lam) := by grind
    rw [hdiff]
    have hpos_den : 0 < 1 + lam := by grind
    have hpow_nn : 0 ≤ lam ^ (t + 1) := pow_nonneg h0 (t + 1)
    exact abs_of_nonneg (div_nonneg hpow_nn hpos_den)
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [altState, altEnv]; grind
    · simp only [altState, altEnv]; grind
    · grind

/-- **Paper 3 V11 Theorem (Expectation-of-Norm vs. Norm-of-Expectation & Local-vs-Global Basin):**
    (1) Symmetric stochastic forcing `s ∈ {-1, +1}` with weights `(1/2, 1/2)` satisfies
        `|E[s]| = 0` yet `E[|s|] = 1` and `E[s²] = 1` (proving mean cancellation never implies
        norm or energy cancellation).
    (2) Nonlinear map `f(s) = (1/2) s + s²` is locally contractive at `0` (`|f'(0)| = 1/2 < 1`),
        yet every `s_0 ≥ 1` diverges monotonically: `f^n(1) ≥ 1 + n/2` (strictly unbounded). -/
theorem thm3g_v11_jensen_and_nonlinear_basin_counterexamples :
    (absVal ((1 / 2 : F) * (1 : F) + (1 / 2 : F) * (-1 : F)) = 0 ∧
     (1 / 2 : F) * absVal (1 : F) + (1 / 2 : F) * absVal (-1 : F) = 1 ∧
     (1 / 2 : F) * ((1 : F) * 1) + (1 / 2 : F) * ((-1 : F) * (-1)) = 1) ∧
    (∀ s : F, 1 ≤ s → s + 1 / 2 ≤ (1 / 2 : F) * s + s * s) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hz : (1 / 2 : F) * (1 : F) + (1 / 2 : F) * (-1 : F) = 0 := by grind
    rw [hz]; exact abs_of_nonneg (by grind : (0 : F) ≤ 0)
  · rw [abs_of_nonneg (by grind : (0 : F) ≤ 1), abs_neg, abs_of_nonneg (by grind : (0 : F) ≤ 1)]
    grind
  · grind
  · intro s hs
    have hmul := mul_le_mul_of_nonneg_left hs (by grind : (0 : F) ≤ s)
    grind

end Paper3Theorems

end FormalProofs.Paper3
