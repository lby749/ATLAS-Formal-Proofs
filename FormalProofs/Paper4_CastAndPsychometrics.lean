import FormalProofs.Common

namespace FormalProofs.Paper4

open FormalProofs OF

section Paper4Theorems

variable {F : Type} [OrderedField F]

/-- Net accuracy change of conditional steering with prior `π_u`, `π_a = 1 - π_u`,
    probe rates `(tpr, fpr)`, unanswerable lift `δ_gain`, and answerable harm `δ_harm`. -/
def castDeltaAcc (πu tpr fpr δgain δharm : F) : F :=
  πu * tpr * δgain - (1 - πu) * fpr * δharm

/-- **Paper 4, Proposition 1 (CAST Prior-Weighted Gating Necessary & Sufficient Condition):**
    (1) Net accuracy improves (`ΔAcc > 0`) if and only if `π_u TPR δ_gain > (1 - π_u) FPR δ_harm`.
    (2) Decoupled-action necessity: whenever `δ_gain ≤ 0` (steering direction fails to help
        or collapses state-mixers), `ΔAcc ≤ 0` for EVERY threshold `τ(L)` (even an oracle probe!).
    (3) Unconditional CAA Pareto collapse: setting `TPR = 1, FPR = 1` strictly degrades accuracy
        whenever `(1 - π_u) δ_harm > π_u δ_gain`. -/
theorem thm4a_cast_iff {πu tpr fpr δgain δharm : F}
    (hπ0 : 0 ≤ πu) (hπ1 : πu ≤ 1)
    (htpr : 0 ≤ tpr) (hfpr : 0 ≤ fpr) (hharm : 0 ≤ δharm) :
    (0 < castDeltaAcc πu tpr fpr δgain δharm ↔
      (1 - πu) * fpr * δharm < πu * tpr * δgain) ∧
    (δgain ≤ 0 → castDeltaAcc πu tpr fpr δgain δharm ≤ 0) ∧
    ((1 - πu) * δharm > πu * δgain → castDeltaAcc πu 1 1 δgain δharm < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold castDeltaAcc; grind
  · intro hgain
    unfold castDeltaAcc
    have h1 : 0 ≤ (1 - πu) * fpr * δharm :=
      mul_nonneg (mul_nonneg (by grind) hfpr) hharm
    have h2 : 0 ≤ πu * tpr := mul_nonneg hπ0 htpr
    have h3 : πu * tpr * δgain ≤ 0 := by
      have := mul_nonneg h2 (by grind : 0 ≤ -δgain); grind
    grind
  · intro hcol
    unfold castDeltaAcc; grind

/-- **Paper 4, Eq. (4) (Fixed-Denominator AB/BA Psychometric Identities):**
    For order-consistent positive/negative pair counts `k_pos, k_neg ≥ 0` with
    `k_pos + k_neg ≤ n` (`n > 0`):
    (1) `|s̄| ≤ OOS ≤ 1`;
    (2) Whenever `OOS > 0`, `s̄_cond = s̄ / OOS = (k_pos - k_neg) / (k_pos + k_neg)` and
        `|s̄_cond| ≤ 1`. -/
theorem thm4b_abba_psychometric_identities {kpos kneg n : F}
    (hkp : 0 ≤ kpos) (hkn : 0 ≤ kneg) (hsum : kpos + kneg ≤ n) (hn : 0 < n) :
    let sbar := (kpos - kneg) / n
    let oos := (kpos + kneg) / n
    absVal sbar ≤ oos ∧ oos ≤ 1 ∧
    (0 < oos →
      sbar / oos = (kpos - kneg) / (kpos + kneg) ∧
      absVal (sbar / oos) ≤ 1) := by
  intro sbar oos
  have hn_ne : n ≠ 0 := by grind
  have hoos_nonneg : 0 ≤ oos := div_nonneg (by grind) hn
  have h1 : absVal sbar ≤ oos := by
    have hsbar_eq : absVal sbar = absVal (kpos - kneg) / n := by
      have hdiv : sbar = (kpos - kneg) * (1 / n) := by dsimp [sbar]; grind
      rw [hdiv, abs_mul, abs_of_nonneg (by have := inv_pos hn; grind : 0 ≤ 1 / n)]
      grind
    rw [hsbar_eq]
    have habs_le : absVal (kpos - kneg) ≤ kpos + kneg := by
      unfold absVal; classical split <;> grind
    exact div_le_div_of_pos_right habs_le hn
  have h2 : oos ≤ 1 := (div_le_iff hn).mpr (by grind)
  refine ⟨h1, h2, ?_⟩
  intro hoos_pos
  have hsum_pos : 0 < kpos + kneg := by
    have h := (div_lt_iff hn).mp (by grind : (0 : F) / n < oos)
    have h0 : (0 : F) / n = 0 := by grind
    dsimp [oos] at hoos_pos
    exact Classical.byContradiction fun hle => by
      have hle0 : kpos + kneg ≤ 0 := by grind
      have hdiv0 : (kpos + kneg) / n ≤ 0 / n := div_le_div_of_pos_right hle0 hn
      grind
  have hsum_ne : kpos + kneg ≠ 0 := by grind
  have hoos_ne : oos ≠ 0 := by grind
  have hratio : sbar / oos = (kpos - kneg) / (kpos + kneg) := by
    dsimp only [sbar, oos]
    have hmul : ((kpos - kneg) / n) / ((kpos + kneg) / n) * (kpos + kneg) = kpos - kneg := by
      have hA : ((kpos - kneg) / n) / ((kpos + kneg) / n) * ((kpos + kneg) / n) = (kpos - kneg) / n := by grind
      have hB := congrArg (· * n) hA
      grind
    grind
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have habs_div : absVal ((kpos - kneg) / (kpos + kneg)) =
      absVal (kpos - kneg) / (kpos + kneg) := by
    have heq : (kpos - kneg) / (kpos + kneg) = (kpos - kneg) * (1 / (kpos + kneg)) := by grind
    rw [heq, abs_mul, abs_of_nonneg (by have := inv_pos hsum_pos; grind : 0 ≤ 1 / (kpos + kneg))]
    grind
  rw [habs_div]
  have habs_le : absVal (kpos - kneg) ≤ kpos + kneg := by
    unfold absVal; classical split <;> grind
  exact (div_le_iff hsum_pos).mpr (by grind)

/- =========================================================================
   V11 Rigorous Mathematical Additions (Paper 4: Identifiability & Prior Shift)
   ========================================================================= -/

/-- **Paper 4 V11 Theorem (Same-Accuracy Different-Capability Counterexample & Prior Sign-Reversal):**
    (1) **Capability Non-Identifiability from Scalar Accuracy**: Two models with opposite
        stratum profiles `M1 = (1, 1/2)` and `M2 = (1/2, 1)` achieve IDENTICAL overall accuracy
        `3/4` at balanced prior `π = 1/2`, yet shifting the evaluation prior to `π = 3/4` vs
        `π = 1/4` strictly reverses their ranking (`7/8 > 5/8` vs `5/8 < 7/8`).
    (2) **Exact Prior-Shift Sign Reversal for CAST**: Holding model weights, probe rates
        `(tpr, fpr)`, and conditional effects `(δgain, δharm)` strictly fixed with
        `A = tpr * δgain > 0` and `B = fpr * δharm > 0`, the exact crossover prior
        `π* = B / (A + B) ∈ (0, 1)` satisfies `castDeltaAcc π* = 0`, `castDeltaAcc π > 0 ↔ π > π*`,
        and `castDeltaAcc π < 0 ↔ π < π*`. Thus benchmark prior shift alone can flip net CAST gain
        from strictly positive to strictly negative. -/
theorem thm4c_v11_nonidentifiability_and_prior_reversal
    {tpr fpr δgain δharm : F}
    (hA : 0 < tpr * δgain) (hB : 0 < fpr * δharm) :
    let A := tpr * δgain
    let B := fpr * δharm
    let πStar := B / (A + B)
    ((1 / 2 : F) * 1 + (1 - 1 / 2) * (1 / 2) = (1 / 2 : F) * (1 / 2) + (1 - 1 / 2) * 1 ∧
     (3 / 4 : F) * (1 / 2) + (1 - 3 / 4) * 1 < (3 / 4 : F) * 1 + (1 - 3 / 4) * (1 / 2) ∧
     (1 / 4 : F) * 1 + (1 - 1 / 4) * (1 / 2) < (1 / 4 : F) * (1 / 2) + (1 - 1 / 4) * 1) ∧
    (0 < πStar ∧ πStar < 1 ∧
     castDeltaAcc πStar tpr fpr δgain δharm = 0 ∧
     ∀ π : F, (0 < castDeltaAcc π tpr fpr δgain δharm ↔ πStar < π) ∧
              (castDeltaAcc π tpr fpr δgain δharm < 0 ↔ π < πStar)) := by
  intro A B πStar
  have hAB : 0 < A + B := by dsimp only [A, B]; grind
  have hAB_ne : A + B ≠ 0 := by grind
  have hπ0 : 0 < πStar := div_pos hB hAB
  have hπ1 : πStar < 1 := (div_lt_iff hAB).mpr (by dsimp only [A, B]; grind)
  have hrew : ∀ π : F, castDeltaAcc π tpr fpr δgain δharm = (A + B) * (π - πStar) := by
    intro π; unfold castDeltaAcc; dsimp only [A, B, πStar]
    have hmul : (tpr * δgain + fpr * δharm) * (fpr * δharm / (tpr * δgain + fpr * δharm)) = fpr * δharm := by grind
    grind
  refine ⟨⟨by grind, by grind, by grind⟩, hπ0, hπ1, ?_, ?_⟩
  · rw [hrew πStar]; grind
  · intro π; rw [hrew π]
    constructor
    · constructor
      · intro hpos
        exact Classical.byContradiction fun hle => by
          have h1 : π - πStar ≤ 0 := by grind
          have h2 := mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ A + B)
          grind
      · intro hlt; exact mul_pos hAB (by grind)
    · constructor
      · intro hneg
        exact Classical.byContradiction fun hge => by
          have h1 : 0 ≤ π - πStar := by grind
          have h2 := mul_nonneg (by grind : 0 ≤ A + B) h1
          grind
      · intro hlt
        have hpos := mul_pos hAB (by grind : 0 < πStar - π)
        grind

end Paper4Theorems

end FormalProofs.Paper4
