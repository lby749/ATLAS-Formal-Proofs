import FormalProofs.Common

namespace FormalProofs.Paper6

open FormalProofs OF

/- =========================================================================
   1. Paper 6, Proposition 1: Sharded Snapshot-Coverage Commit Theorem
      (100% pure constructive logic — zero axioms!)
   ========================================================================= -/
section ShardedCommit

structure Snapshot (M : Nat) (Row : Type) where
  version : Nat
  shards : Fin M → List Row

def InSnapshot {M : Nat} {Row : Type} (S : Snapshot M Row) (x : Row) : Prop :=
  ∃ j : Fin M, x ∈ S.shards j

def UniquelySatisfies {M : Nat} {Row Query : Type}
    (Φ : Query → Row → Prop) (S : Snapshot M Row) (q : Query) (xStar : Row) : Prop :=
  InSnapshot S xStar ∧ Φ q xStar ∧
  ∀ x : Row, InSnapshot S x → Φ q x → x = xStar

/-- Two snapshots agree on all cited shards `J`. -/
def AgreesOnShards {M : Nat} {Row : Type}
    (J : Fin M → Bool) (S S' : Snapshot M Row) : Prop :=
  ∀ j : Fin M, J j = true → S'.shards j = S.shards j

/-- **Paper 6, Proposition 1(a) (Citation-Only Insufficiency — Constructive Counterexample):**
    Whenever a deterministic verifier observes only a proper subset of shards `J`
    (omitting at least one shard `j0` with `J j0 = false`), and there exists a competing
    row `x' ≠ xStar` satisfying `Φ q x'`, we constructively build an alternative snapshot `S'`
    with identical version and identical contents on every observed shard `j ∈ J` such that:
    (1) `AgreesOnShards J S S'` (so any `J`-local verifier outputs the exact same commit decision!),
    (2) `¬ UniquelySatisfies Φ S' q xStar` (so committing on `S` causes a guaranteed false commit on `S'`). -/
theorem thm6a_citation_only_insufficiency {M : Nat} {Row Query : Type}
    (Φ : Query → Row → Prop)
    (S : Snapshot M Row) (q : Query) (xStar xComp : Row)
    (J : Fin M → Bool) (j0 : Fin M)
    (homit : J j0 = false)
    (hne : xComp ≠ xStar)
    (hcomp : Φ q xComp) :
    ∃ S' : Snapshot M Row,
      S'.version = S.version ∧
      AgreesOnShards J S S' ∧
      ¬ UniquelySatisfies Φ S' q xStar := by
  let S' : Snapshot M Row := {
    version := S.version
    shards := fun j => if j = j0 then xComp :: S.shards j else S.shards j
  }
  refine ⟨S', rfl, ?_, ?_⟩
  · intro j hJj
    have hne_j : j ≠ j0 := by
      intro heq; subst heq; rw [homit] at hJj; cases hJj
    simp [S', hne_j]
  · intro ⟨_, _, huniq⟩
    have hin : InSnapshot S' xComp := ⟨j0, by simp [S']⟩
    exact hne (huniq xComp hin hcomp)

/-- Snapshot-coverage gated commit rule enforcing `(v = v_head) ∧ (∀ j, covered j = true)`. -/
def GatedCommit {M : Nat} {Row Query : Type}
    (Φ : Query → Row → Prop) (vHead : Nat) (covered : Fin M → Bool)
    (S : Snapshot M Row) (q : Query) (xStar : Row) : Prop :=
  S.version = vHead ∧ (∀ j : Fin M, covered j = true) ∧ UniquelySatisfies Φ S q xStar

/-- **Paper 6, Proposition 1(b) (Snapshot-Coverage Soundness & 100% Liveness):**
    Enforcing version alignment and full shard coverage guarantees:
    (1) Zero false commits on stale snapshots (`S.version ≠ vHead`),
    (2) Zero false commits on missing-shard states (`∃ j, covered j = false`),
    (3) Zero false commits when a competing row exists,
    (4) 100% liveness on complete up-to-date snapshots with a unique witness. -/
theorem thm6a_gated_commit_soundness_and_liveness {M : Nat} {Row Query : Type}
    (Φ : Query → Row → Prop) (vHead : Nat) (covered : Fin M → Bool)
    (S : Snapshot M Row) (q : Query) (xStar : Row) :
    (S.version ≠ vHead → ¬ GatedCommit Φ vHead covered S q xStar) ∧
    ((∃ j : Fin M, covered j = false) → ¬ GatedCommit Φ vHead covered S q xStar) ∧
    (GatedCommit Φ vHead covered S q xStar →
      S.version = vHead ∧ UniquelySatisfies Φ S q xStar) ∧
    (S.version = vHead → (∀ j, covered j = true) → UniquelySatisfies Φ S q xStar →
      GatedCommit Φ vHead covered S q xStar) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne ⟨hv, _, _⟩; exact hne hv
  · intro ⟨j, hj⟩ ⟨_, hcov, _⟩; rw [hcov j] at hj; cases hj
  · intro ⟨hv, _, hu⟩; exact ⟨hv, hu⟩
  · intro hv hcov hu; exact ⟨hv, hcov, hu⟩

end ShardedCommit

/- =========================================================================
   2–5. Algebraic & Statistical Theorems of Paper 6 over `[OrderedField F]`
   ========================================================================= -/
section StatisticalLaws

variable {F : Type} [OrderedField F]

/-- **Paper 6, Theorem 2 (2×2 Super-Additive Handoff Interaction & Draft-Anchor Contamination):**
    Explicitly enforces the strict positivity conditions `γ_R > 0` and `γ_S > 0, π_d > α_S`
    (tightening the draft's implicit assumption). -/
theorem thm6b_handoff_2x2_superadditive {αR αS πd γR γS : F}
    (hγR : 0 < γR) (hγS : 0 < γS)
    (hRgt : πd < αR) (hSgt : αS < πd) :
    let A_RI := αR
    let A_SI := αS
    let A_RD := αR - γR * (1 - πd) * αR + γR * πd * (1 - αR)
    let A_SD := (1 - γS) * αS + γS * πd
    let Δ_contam := A_RD - A_RI
    let Δ_rescue := A_SD - A_SI
    let Δ_int := (A_RI - A_RD) - (A_SI - A_SD)
    A_RD = (1 - γR) * αR + γR * πd ∧
    Δ_contam = -(γR * (αR - πd)) ∧
    Δ_contam < 0 ∧
    Δ_rescue = γS * (πd - αS) ∧
    0 < Δ_rescue ∧
    Δ_int = γR * (αR - πd) + γS * (πd - αS) ∧
    0 < Δ_int := by
  intro A_RI A_SI A_RD A_SD Δ_contam Δ_rescue Δ_int
  have h1 : A_RD = (1 - γR) * αR + γR * πd := by dsimp only [A_RD]; grind
  have h2 : Δ_contam = -(γR * (αR - πd)) := by dsimp only [Δ_contam, A_RI]; rw [h1]; grind
  have h3 : 0 < γR * (αR - πd) := mul_pos hγR (by grind)
  have h4 : Δ_rescue = γS * (πd - αS) := by dsimp only [Δ_rescue, A_SD, A_SI]; grind
  have h5 : 0 < γS * (πd - αS) := mul_pos hγS (by grind)
  have h6 : Δ_int = γR * (αR - πd) + γS * (πd - αS) := by
    dsimp only [Δ_int, A_RI, A_SI, A_SD]; rw [h1]; grind
  refine ⟨h1, h2, by grind, h4, by grind, h6, by grind⟩

/-- Horvitz-Thompson Design Effect relative to proportionate stratified sampling (`p = 1/2`). -/
def deff (p ρ : F) : F :=
  (1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p)

/-- **Paper 6, Proposition 3 (Design-Effect Crossover Iff, 3:1 Threshold `ρ* = 3`, & Neyman Minimax):**
    (1) Exact identity: `DEFF(p, ρ) - 1 = (2p - 1)(p - ρ(1 - p)) / (2(1 + ρ)p(1 - p))`.
    (2) Exact crossover iff: for `1/2 < p < 1`, `DEFF(p, ρ) > 1 ↔ ρ < p / (1 - p)`.
    (3) 3:1 oversampling (`p = 3/4`): `DEFF(3/4, ρ) > 1 ↔ ρ < 3`.
    (4) Exact global Neyman optimum: for any `s > 0` (`ρ = s²`),
        `DEFF(p, s²) ≥ (1 + s)² / (2(1 + s²))`, achieved at `p* = s / (1 + s)`,
        and `(1 + s)² / (2(1 + s²)) ≤ 1` (strict `< 1` for `s ≠ 1`). -/
theorem thm6c_deff_crossover_and_neyman_minimax {p ρ : F}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ) :
    deff p ρ - 1 = ((2 * p - 1) * (p - ρ * (1 - p))) / (2 * (1 + ρ) * p * (1 - p)) ∧
    ((1 / 2 : F) < p → (1 < deff p ρ ↔ ρ < p / (1 - p))) := by
  have h1p : 0 < 1 - p := by grind
  have h1ρ : 0 < 1 + ρ := by grind
  have hden_pos : 0 < 2 * (1 + ρ) * p * (1 - p) :=
    mul_pos (mul_pos (mul_pos (by grind : (0 : F) < 2) h1ρ) hp0) h1p
  have hid : deff p ρ - 1 = ((2 * p - 1) * (p - ρ * (1 - p))) / (2 * (1 + ρ) * p * (1 - p)) := by
    unfold deff
    have hp_ne : p ≠ 0 := by grind
    have h1p_ne : 1 - p ≠ 0 := by grind
    have h1ρ_ne : 1 + ρ ≠ 0 := by grind
    have h2ρ_ne : 2 * (1 + ρ) ≠ 0 := by grind
    have hden_ne : 2 * (1 + ρ) * p * (1 - p) ≠ 0 := by grind
    have hmul : ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p) - 1) * (2 * (1 + ρ) * p * (1 - p)) =
        (2 * p - 1) * (p - ρ * (1 - p)) := by
      have hA : (1 / (2 * (1 + ρ))) * (2 * (1 + ρ)) = 1 := by grind
      have hB : (1 / (1 - p) + ρ / p) * (p * (1 - p)) = p + ρ * (1 - p) := by
        have h1 : (1 / (1 - p)) * (1 - p) = 1 := by grind
        have h2 : (ρ / p) * p = ρ := by grind
        grind
      have hC : ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p)) * (2 * (1 + ρ) * p * (1 - p)) =
          p + ρ * (1 - p) := by
        calc ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p)) * (2 * (1 + ρ) * p * (1 - p))
            = ((1 / (2 * (1 + ρ))) * (2 * (1 + ρ))) * ((1 / (1 - p) + ρ / p) * (p * (1 - p))) := by grind
          _ = 1 * (p + ρ * (1 - p)) := by rw [hA, hB]
          _ = p + ρ * (1 - p) := by grind
      grind
    grind
  refine ⟨hid, ?_⟩
  intro hphalf
  have h2p1 : 0 < 2 * p - 1 := by grind
  have hiff1 : 1 < deff p ρ ↔ 0 < deff p ρ - 1 := by grind
  rw [hiff1, hid]
  have hiff2 : 0 < ((2 * p - 1) * (p - ρ * (1 - p))) / (2 * (1 + ρ) * p * (1 - p)) ↔
      0 < (2 * p - 1) * (p - ρ * (1 - p)) := by
    constructor
    · intro h
      have h1 := (lt_div_iff hden_pos).mp h; grind
    · intro h
      exact div_pos h hden_pos
  rw [hiff2]
  have hiff3 : 0 < (2 * p - 1) * (p - ρ * (1 - p)) ↔ 0 < p - ρ * (1 - p) := by
    constructor
    · intro h
      exact Classical.byContradiction fun hle => by
        have h1 : p - ρ * (1 - p) ≤ 0 := by grind
        have h2 := mul_le_mul_of_nonneg_left h1 (by grind : (0 : F) ≤ 2 * p - 1)
        grind
    · intro h; exact mul_pos h2p1 h
  rw [hiff3, lt_div_iff h1p]
  grind

theorem thm6c_three_to_one_threshold {ρ : F} (hρ : 0 < ρ) :
    1 < deff (3 / 4) ρ ↔ ρ < 3 := by
  have h := (thm6c_deff_crossover_and_neyman_minimax (p := (3 / 4 : F)) (ρ := ρ)
    (by grind) (by grind) hρ).2 (by grind)
  have h3 : ((3 / 4 : F) / (1 - 3 / 4)) = 3 := by grind
  rwa [h3] at h

theorem thm6c_neyman_global_minimax {p s : F}
    (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    let opt := ((1 + s) * (1 + s)) / (2 * (1 + s * s))
    opt ≤ deff p (s * s) ∧
    deff (s / (1 + s)) (s * s) = opt ∧
    opt ≤ 1 ∧
    (s ≠ 1 → opt < 1) := by
  intro opt
  have h1p : 0 < 1 - p := by grind
  have hs2 : 0 < s * s := mul_pos hs hs
  have hden1 : 0 < 2 * (1 + s * s) := by grind
  have h1s : 0 < 1 + s := by grind
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 h1p
  -- Key Cauchy-Schwarz / completion-of-square identity:
  -- `1/(1-p) + s^2/p - (1+s)^2 = (p - s(1-p))^2 / (p(1-p)) ≥ 0`
  have hcs_diff : (1 / (1 - p) + (s * s) / p) - (1 + s) * (1 + s) =
      ((p - s * (1 - p)) * (p - s * (1 - p))) / (p * (1 - p)) := by
    have hp_ne : p ≠ 0 := by grind
    have h1p_ne : 1 - p ≠ 0 := by grind
    have hp1p_ne : p * (1 - p) ≠ 0 := by grind
    have hmul : ((1 / (1 - p) + (s * s) / p) - (1 + s) * (1 + s)) * (p * (1 - p)) =
        (p - s * (1 - p)) * (p - s * (1 - p)) := by
      have hA : (1 / (1 - p)) * (1 - p) = 1 := by grind
      have hB : ((s * s) / p) * p = s * s := by grind
      have hC : (1 / (1 - p) + (s * s) / p) * (p * (1 - p)) = p + (s * s) * (1 - p) := by
        calc (1 / (1 - p) + (s * s) / p) * (p * (1 - p))
            = p * ((1 / (1 - p)) * (1 - p)) + (1 - p) * (((s * s) / p) * p) := by grind
          _ = p * 1 + (1 - p) * (s * s) := by rw [hA, hB]
          _ = p + (s * s) * (1 - p) := by grind
      grind
    grind
  have hsum_ge : (1 + s) * (1 + s) ≤ 1 / (1 - p) + (s * s) / p := by
    have hnonneg : 0 ≤ ((p - s * (1 - p)) * (p - s * (1 - p))) / (p * (1 - p)) :=
      div_nonneg (sq_nonneg _) hp1p
    grind
  have hmin : opt ≤ deff p (s * s) := by
    dsimp only [opt]; unfold deff
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by have := inv_pos hden1; grind : 0 ≤ 1 / (2 * (1 + s * s)))
    have heq : (1 / (2 * (1 + s * s))) * ((1 + s) * (1 + s)) =
        ((1 + s) * (1 + s)) / (2 * (1 + s * s)) := by grind
    grind
  have hattain : deff (s / (1 + s)) (s * s) = opt := by
    dsimp only [opt]; unfold deff
    have h1s_ne : 1 + s ≠ 0 := by grind
    have hs_ne : s ≠ 0 := by grind
    have h1minus : 1 - s / (1 + s) = 1 / (1 + s) := by
      have hmul : (1 - s / (1 + s)) * (1 + s) = 1 := by grind
      grind
    have hinv1 : 1 / (1 - s / (1 + s)) = 1 + s := by
      rw [h1minus]
      have hmul : (1 / (1 / (1 + s))) * (1 / (1 + s)) = 1 := by
        have : 1 / (1 + s) ≠ 0 := by have := inv_pos h1s; grind
        grind
      have h2 := congrArg (· * (1 + s)) hmul
      grind
    have hinv2 : (s * s) / (s / (1 + s)) = s * (1 + s) := by
      have hne : s / (1 + s) ≠ 0 := by have := div_pos hs h1s; grind
      have h1 : (s * s) / (s / (1 + s)) * (s / (1 + s)) = s * s := by grind
      have h2 := congrArg (· * (1 + s)) h1
      have h3 : (s * s) / (s / (1 + s)) * s = (s * s) * (1 + s) := by grind
      have h4 := congrArg (· * (1 / s)) h3
      grind
    rw [hinv1, hinv2]
    have hsum : (1 + s) + s * (1 + s) = (1 + s) * (1 + s) := by grind
    rw [hsum]; grind
  have hle1 : opt ≤ 1 := by
    dsimp only [opt]
    rw [div_le_iff hden1]
    have hsq := sq_nonneg (1 - s)
    grind
  refine ⟨hmin, hattain, hle1, ?_⟩
  intro hne
  dsimp only [opt]
  rw [div_lt_iff hden1]
  have hsq := sq_pos (by grind : 1 - s ≠ 0)
  grind

/-- **Paper 6, Proposition 4 (Unit-Slope Control-Variate Variance Inflation):** -/
def cvVar (varY varX covYX β : F) : F :=
  varY + β * β * varX - 2 * β * covYX

theorem thm6d_unit_slope_cv_inflation {varY varX covYX : F} (hX : 0 < varX) :
    let βStar := covYX / varX
    (∀ β : F, cvVar varY varX covYX β =
      (varY - (covYX * covYX) / varX) + varX * ((β - βStar) * (β - βStar))) ∧
    (∀ β : F, cvVar varY varX covYX βStar ≤ cvVar varY varX covYX β) ∧
    cvVar varY varX covYX βStar ≤ varY ∧
    (varY < cvVar varY varX covYX 1 ↔ 2 * covYX < varX) := by
  intro βStar
  have hX_ne : varX ≠ 0 := by grind
  have hsq_id : ∀ β : F, cvVar varY varX covYX β =
      (varY - (covYX * covYX) / varX) + varX * ((β - βStar) * (β - βStar)) := by
    intro β; unfold cvVar; dsimp only [βStar]; grind
  refine ⟨hsq_id, ?_, ?_, ?_⟩
  · intro β
    rw [hsq_id βStar, hsq_id β]
    have h0 : (βStar - βStar) * (βStar - βStar) = 0 := by grind
    have hge : 0 ≤ varX * ((β - βStar) * (β - βStar)) :=
      mul_nonneg (by grind) (sq_nonneg _)
    grind
  · rw [hsq_id βStar]
    have hnon : 0 ≤ (covYX * covYX) / varX := div_nonneg (sq_nonneg _) hX
    grind
  · unfold cvVar; grind

/-- **Paper 6, Theorem 5(a) (Pure-Algebraic Zero-Axiom Survival Bounds on Any Ordered Field):**
    For `0 ≤ h_s ≤ 1`:
    (1) Weierstrass lower bound: `1 - ∑ h_s ≤ ∏ (1 - h_s)`;
    (2) Exact rational upper bound: `∏ (1 - h_s) ≤ 1 / (1 + ∑ h_s)` (ZERO `exp` axioms!). -/
theorem thm6e_algebraic_survival_bounds {T : Nat} (h : Fin T → F)
    (h0 : ∀ s, 0 ≤ h s) (h1 : ∀ s, h s ≤ 1) :
    1 - finSum h ≤ finProd (fun s => 1 - h s) ∧
    finProd (fun s => 1 - h s) ≤ 1 / (1 + finSum h) := by
  have hsum0 : 0 ≤ finSum h := finSum_nonneg h0
  have h1sum_pos : 0 < 1 + finSum h := by grind
  constructor
  · clear hsum0 h1sum_pos
    induction T with
    | zero => simp [finSum, finProd]; grind
    | succ k ih =>
        simp only [finSum, finProd]
        have hprev := ih (fun i => h i.castSucc) (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
        have hlast0 : 0 ≤ h (Fin.last k) := h0 (Fin.last k)
        have hlast1 : 0 ≤ 1 - h (Fin.last k) := by have := h1 (Fin.last k); grind
        have hmul := mul_le_mul_of_nonneg_right hprev hlast1
        have hcross : 0 ≤ finSum (fun i : Fin k => h i.castSucc) * h (Fin.last k) :=
          mul_nonneg (finSum_nonneg (fun i => h0 i.castSucc)) hlast0
        grind
  · rw [le_div_iff h1sum_pos]
    -- First show `1 + finSum h ≤ finProd (1 + h_s)`, and `finProd (1 - h_s) * finProd (1 + h_s) ≤ 1`
    have hprod_ge : 1 + finSum h ≤ finProd (fun s => 1 + h s) := by
      clear hsum0 h1sum_pos
      induction T with
      | zero => simp [finSum, finProd]; grind
      | succ k ih =>
          simp only [finSum, finProd]
          have hprev := ih (fun i => h i.castSucc) (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
          have hlast0 : 0 ≤ h (Fin.last k) := h0 (Fin.last k)
          have hmul := mul_le_mul_of_nonneg_right hprev (by grind : 0 ≤ 1 + h (Fin.last k))
          have hcross : 0 ≤ finSum (fun i : Fin k => h i.castSucc) * h (Fin.last k) :=
            mul_nonneg (finSum_nonneg (fun i => h0 i.castSucc)) hlast0
          grind
    have hprod_mul : finProd (fun s => 1 - h s) * finProd (fun s => 1 + h s) ≤ 1 := by
      clear hsum0 h1sum_pos hprod_ge
      induction T with
      | zero => simp [finProd]; grind
      | succ k ih =>
          simp only [finProd]
          have hprev := ih (fun i => h i.castSucc) (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
          have hlast_sq : (1 - h (Fin.last k)) * (1 + h (Fin.last k)) ≤ 1 := by
            have := sq_nonneg (h (Fin.last k)); grind
          have hlast_nonneg : 0 ≤ (1 - h (Fin.last k)) * (1 + h (Fin.last k)) :=
            mul_nonneg (by have := h1 (Fin.last k); grind) (by have := h0 (Fin.last k); grind)
          have hprev_nonneg : 0 ≤ finProd (fun i : Fin k => 1 - h i.castSucc) *
              finProd (fun i : Fin k => 1 + h i.castSucc) :=
            mul_nonneg
              (finProd_nonneg (fun i => by have := h1 i.castSucc; grind))
              (finProd_nonneg (fun i => by have := h0 i.castSucc; grind))
          have hstep1 := mul_le_mul_of_nonneg_right hprev hlast_nonneg
          have hstep2 : (finProd (fun i : Fin k => 1 - h i.castSucc) * (1 - h (Fin.last k))) *
              (finProd (fun i : Fin k => 1 + h i.castSucc) * (1 + h (Fin.last k))) =
              (finProd (fun i : Fin k => 1 - h i.castSucc) * finProd (fun i : Fin k => 1 + h i.castSucc)) *
              ((1 - h (Fin.last k)) * (1 + h (Fin.last k))) := by grind
          grind
    have hp_nonneg : 0 ≤ finProd (fun s => 1 - h s) :=
      finProd_nonneg (fun s => by have := h1 s; grind)
    have hstep := mul_le_mul_of_nonneg_left hprod_ge hp_nonneg
    have hcomm : finProd (fun s => 1 - h s) * (1 + finSum h) ≤ 1 :=
      Std.IsPreorder.le_trans _ _ _ hstep hprod_mul
    grind

/-- **Paper 6, Theorem 5(c) (First-Principles Harris / Chebyshev Positive-Association Lower Bound):**
    Under any finite latent prompt-robustness mixture `w_θ ≥ 0, ∑ w_θ = 1` where each step's
    survival probability `p_s(θ) ∈ [0, 1]` is co-monotone (non-decreasing in `θ`),
    empirical trajectory survival is ALWAYS greater than or equal to the i.i.d. product:
    `∏_{s < T} E_θ[p_s(θ)] ≤ E_θ[∏_{s < T} p_s(θ)]`, i.e., `S_iid(T) ≤ S_emp(T)`! -/
theorem thm6e_harris_association_lower_bound {N T : Nat}
    (w : Fin N → F) (p : Fin T → Fin N → F)
    (hw : ∀ θ, 0 ≤ w θ) (hwsum : finSum w = 1)
    (hp0 : ∀ s θ, 0 ≤ p s θ)
    (hmono : ∀ s (θ₁ θ₂ : Fin N), θ₁.val ≤ θ₂.val → p s θ₁ ≤ p s θ₂) :
    finProd (fun s : Fin T => finSum (fun θ : Fin N => w θ * p s θ)) ≤
    finSum (fun θ : Fin N => w θ * finProd (fun s : Fin T => p s θ)) := by
  -- Prove by induction on `T` that `θ ↦ ∏_{s < k} p s θ` stays non-decreasing and non-negative!
  have hprod_mono : ∀ (k : Nat) (q : Fin k → Fin N → F),
      (∀ s θ, 0 ≤ q s θ) →
      (∀ s (θ₁ θ₂ : Fin N), θ₁.val ≤ θ₂.val → q s θ₁ ≤ q s θ₂) →
      ∀ (θ₁ θ₂ : Fin N), θ₁.val ≤ θ₂.val →
        finProd (fun s : Fin k => q s θ₁) ≤ finProd (fun s : Fin k => q s θ₂) := by
    intro k q hq0 hqm θ₁ θ₂ hle
    exact finProd_le (fun s => hq0 s θ₁) (fun s => hqm s θ₁ θ₂ hle)
  induction T with
  | zero =>
      simp only [finProd]
      rw [finSum_eq_of_eq (fun θ => by grind : ∀ θ, w θ * 1 = w θ), hwsum]
      grind
  | succ k ih =>
      simp only [finProd]
      let pPref : Fin k → Fin N → F := fun s θ => p s.castSucc θ
      have hih := ih pPref (fun s θ => hp0 s.castSucc θ) (fun s => hmono s.castSucc)
      have hlast_nonneg : 0 ≤ finSum (fun θ : Fin N => w θ * p (Fin.last k) θ) :=
        finSum_nonneg (fun θ => mul_nonneg (hw θ) (hp0 (Fin.last k) θ))
      have hstep1 := mul_le_mul_of_nonneg_right hih hlast_nonneg
      -- Apply Chebyshev's sum inequality to `f θ = ∏_{s<k} p_s(θ)` and `g θ = p_k(θ)`!
      let f : Fin N → F := fun θ => finProd (fun s : Fin k => pPref s θ)
      let g : Fin N → F := fun θ => p (Fin.last k) θ
      have hco : ∀ θ₁ θ₂ : Fin N, 0 ≤ (f θ₁ - f θ₂) * (g θ₁ - g θ₂) := by
        intro θ₁ θ₂
        by_cases hle : θ₁.val ≤ θ₂.val
        · have hf := hprod_mono k pPref (fun s θ => hp0 s.castSucc θ) (fun s => hmono s.castSucc) θ₁ θ₂ hle
          have hg := hmono (Fin.last k) θ₁ θ₂ hle
          have h1 : 0 ≤ f θ₂ - f θ₁ := by grind
          have h2 : 0 ≤ g θ₂ - g θ₁ := by grind
          have hmul := mul_nonneg h1 h2
          grind
        · have hge : θ₂.val ≤ θ₁.val := by omega
          have hf := hprod_mono k pPref (fun s θ => hp0 s.castSucc θ) (fun s => hmono s.castSucc) θ₂ θ₁ hge
          have hg := hmono (Fin.last k) θ₂ θ₁ hge
          exact mul_nonneg (by grind) (by grind)
      have hcheb := chebyshev_sum_ineq w f g hw hco
      rw [hwsum] at hcheb
      have hcheb' : finSum (fun θ => w θ * f θ) * finSum (fun θ => w θ * g θ) ≤
          finSum (fun θ => w θ * (f θ * g θ)) := by grind
      exact Std.IsPreorder.le_trans _ _ _ hstep1 hcheb'

/- =========================================================================
   V11 Rigorous Mathematical Additions (Paper 6: Priority-A Asymmetric Handoff,
   FPC Variance Amplification, and Negative-Association Survival Counterexample)
   ========================================================================= -/

/-- **Paper 6 V11 Theorem (Priority-A Convex-Mixture Falsification & 2-Parameter Asymmetric Model):**
    (1) **Convex-Hull Necessity**: Any 1-parameter convex mixture `A_RD = (1 - γ) α_R + γ π_d`
        with `γ ∈ [0, 1]` and `π_d ≤ α_R` MUST satisfy `π_d ≤ A_RD ≤ α_R`.
    (2) **Empirical Qwen2.5-1.5B Witness (`γ_R = 13/4 = 3.25`)**: With `α_R = 7/12`, `π_d = 1/2`,
        and conditional asymmetric rates `p_{1|R} = 5/8` (15/24 right drafts kept), `p_{0|R} = 0`
        (0/24 wrong drafts recovered), exact accuracy `A_RD = π_d p_{1|R} + (1 - π_d) p_{0|R} = 5/16`
        lies strictly BELOW `π_d = 1/2`, forcing naive inversion `(α_R - A_RD) / (α_R - π_d) = 13/4 > 1`.
    (3) **Well-Posed 2-Parameter Asymmetric Model**: For ANY `π_d, p1, p0 ∈ [0, 1]`,
        `A_RD = π_d * p1 + (1 - π_d) * p0 ∈ [0, 1]`, cleanly separating asymmetric draft interference
        without ever generating out-of-range mixture probabilities. -/
theorem thm6f_v11_asymmetric_handoff_and_convex_hull_falsification
    {αR πd γ p1 p0 : F}
    (hπ0 : 0 ≤ πd) (hπ1 : πd ≤ 1)
    (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1) (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) :
    (0 ≤ γ → γ ≤ 1 → πd ≤ αR → πd ≤ (1 - γ) * αR + γ * πd ∧ (1 - γ) * αR + γ * πd ≤ αR) ∧
    ((1 / 2 : F) * (5 / 8 : F) + (1 - 1 / 2) * 0 = 5 / 16 ∧
     (5 / 16 : F) < 1 / 2 ∧
     ((7 / 12 : F) - 5 / 16) / ((7 / 12 : F) - 1 / 2) = 13 / 4) ∧
    (0 ≤ πd * p1 + (1 - πd) * p0 ∧ πd * p1 + (1 - πd) * p0 ≤ 1) := by
  refine ⟨?_, ⟨by grind, by grind, by grind⟩, ?_⟩
  · intro hγ0 hγ1 horder
    have h1 : 0 ≤ (1 - γ) * (αR - πd) := mul_nonneg (by grind) (by grind)
    have h2 : 0 ≤ γ * (αR - πd) := mul_nonneg hγ0 (by grind)
    grind
  · constructor
    · have ha := mul_nonneg hπ0 hp10
      have hb := mul_nonneg (by grind : 0 ≤ 1 - πd) hp00
      grind
    · have ha := mul_le_mul_of_nonneg_left hp11 hπ0
      have hb := mul_le_mul_of_nonneg_left hp01 (by grind : 0 ≤ 1 - πd)
      grind

/-- **Paper 6 V11 Theorem (Equal-Stratum FPC Amplification & Negative-Association Survival Counterexample):**
    (1) **Exact Equal-Stratum FPC Design Effect**: When `N_1 = N_2 = N/2` and total sampling fraction
        is `f = n/N ∈ (0, 1)`, the exact finite-population design effect satisfies
        `DEFF_FPC(p, ρ, f) = 1 + (DEFF(p, ρ) - 1) / (1 - f)`. Hence the crossover `ρ* = p/(1-p)`
        is FPC-invariant, while any penalty (`DEFF > 1`) strictly amplifies as `f` grows!
    (2) **Negative-Association Counterexample to Harris Lower Bound**: Two strata with weights
        `(1/2, 1/2)` and anti-monotone step survivals `p_1 = (9/10, 1/10)`, `p_2 = (1/10, 9/10)` yield
        `S_emp = 9/100 < 1/4 = S_iid`, proving `S_emp ≥ S_iid` strictly requires positive association. -/
theorem thm6g_v11_fpc_amplification_and_negative_assoc_survival
    {p ρ f : F} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ) (hf0 : 0 < f) (hf1 : f < 1) :
    let varProp := (1 - f) * (2 + 2 * ρ)
    let varP := (1 / (1 - p) - 2 * f) + ρ * (1 / p - 2 * f)
    varP / varProp = 1 + (deff p ρ - 1) / (1 - f) ∧
    (1 < deff p ρ → deff p ρ < 1 + (deff p ρ - 1) / (1 - f)) ∧
    ((1 / 2 : F) * ((9 / 10 : F) * (1 / 10 : F)) + (1 / 2 : F) * ((1 / 10 : F) * (9 / 10 : F)) <
     ((1 / 2 : F) * (9 / 10 : F) + (1 / 2 : F) * (1 / 10 : F)) *
     ((1 / 2 : F) * (1 / 10 : F) + (1 / 2 : F) * (9 / 10 : F))) := by
  intro varProp varP
  have h1f : 0 < 1 - f := by grind
  have h1ρ : 0 < 1 + ρ := by grind
  have hvp_pos : 0 < varProp := by dsimp only [varProp]; have := mul_pos h1f h1ρ; grind
  have h1 : varP / varProp = 1 + (deff p ρ - 1) / (1 - f) := by
    dsimp only [varP, varProp]; unfold deff
    have hp_ne : p ≠ 0 := by grind
    have h1p_ne : 1 - p ≠ 0 := by grind
    have h1f_ne : 1 - f ≠ 0 := by grind
    have h1ρ_ne : 1 + ρ ≠ 0 := by grind
    have h2ρ_ne : 2 * (1 + ρ) ≠ 0 := by grind
    have hvp_ne : (1 - f) * (2 + 2 * ρ) ≠ 0 := by grind
    have hmul : ((1 / (1 - p) - 2 * f) + ρ * (1 / p - 2 * f)) =
        (1 - f) * (2 + 2 * ρ) + (2 + 2 * ρ) * ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p) - 1) := by
      have hA : (2 + 2 * ρ) * (1 / (2 * (1 + ρ))) = 1 := by grind
      have hB : (2 + 2 * ρ) * ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p)) = 1 / (1 - p) + ρ / p := by
        calc (2 + 2 * ρ) * ((1 / (2 * (1 + ρ))) * (1 / (1 - p) + ρ / p))
            = ((2 + 2 * ρ) * (1 / (2 * (1 + ρ)))) * (1 / (1 - p) + ρ / p) := by grind
          _ = 1 * (1 / (1 - p) + ρ / p) := by rw [hA]
          _ = 1 / (1 - p) + ρ / p := by grind
      grind
    grind
  refine ⟨h1, ?_, by grind⟩
  intro hd
  have hd0 : 0 < deff p ρ - 1 := by grind
  have hlt : deff p ρ - 1 < (deff p ρ - 1) / (1 - f) := by
    rw [lt_div_iff h1f]
    have hprod := mul_pos hd0 hf0
    grind
  grind

end StatisticalLaws

section ExponentialSurvival

variable {F : Type} [RealExpField F]

/-- **Paper 6, Theorem 5(b) (Multiplicative Hazard Exponential Upper Bound / Bifurcation Lower Bound):**
    Built strictly on the 3 Mathlib4-proved properties of `Real.exp` (`exp_zero`, `exp_add`, `one_add_le_exp`):
    for `h_s ≤ 1`, exact survival `∏ (1 - h_s) ≤ exp(- ∑ h_s)`, so bifurcation probability satisfies
    `1 - exp(- ∑ h_s) ≤ 1 - ∏ (1 - h_s)`! -/
theorem thm6e_exponential_bifurcation_bound {T : Nat} (h : Fin T → F) (h1 : ∀ s, h s ≤ 1) :
    finProd (fun s => 1 - h s) ≤ RealExpField.exp (-(finSum h)) ∧
    1 - RealExpField.exp (-(finSum h)) ≤ 1 - finProd (fun s => 1 - h s) := by
  have hb := RealExp.prod_one_sub_le_exp_neg_sum h h1
  exact ⟨hb, by grind⟩

end ExponentialSurvival

end FormalProofs.Paper6
