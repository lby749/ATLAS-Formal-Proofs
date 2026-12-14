import FormalProofs.Paper5_KKTEditing
import FormalProofs.Paper2_SingularNorm
/- Extensions to the algebraic proofs. The compatibility hypothesis is
   Dᵀ B M = Dᵀ. It permits singular Gram matrices and does not require
   constructing a Moore-Penrose inverse in Lean. -/
namespace FormalProofs.Paper5
open FormalProofs OF
variable {F : Type} [OrderedField F]
theorem compatible_gram_minimizer {d dff nt : Nat}
    (G Ginv Ghalf GhalfInv : Fin dff → Fin dff → F)
    (Kt : Fin nt → Fin dff → F)
    (Minv : Fin nt → Fin nt → F)
    (Dt : Fin nt → Fin d → F)
    (hGhalf_sym : matTrans Ghalf = Ghalf)
    (hG_fac : matMul Ghalf Ghalf = G)
    (hG_inv : matMul Ginv G = matId dff)
    (hGhalf_inv : matMul Ghalf GhalfInv = matId dff)
    (hcompat : matMul (matTrans Dt) (matMul Minv (matMul (matMul Kt Ginv) (matTrans Kt))) = matTrans Dt) :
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
      _ = matTrans Dt := hcompat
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


end FormalProofs.Paper5
namespace FormalProofs.Paper2
open FormalProofs OF
variable {F : Type} [OrderedField F]
/-- Speed times the change-of-variable factor. No division by cos(phi). -/
theorem angle_product {c0 s0 cp sp ρ : F}
    (h0 : c0 * c0 + s0 * s0 = 1) (hp : cp * cp + sp * sp = 1)
    (hs0 : s0 ≠ 0) (hρ : ρ ≠ 0)
    (hsdiff : s0 * cp - c0 * sp ≠ 0) :
    let sdiff := s0 * cp - c0 * sp
    let α := sp / (ρ * sdiff)
    angSpeed c0 s0 ρ α * (s0 / (ρ * (sdiff * sdiff))) = 1 := by
  intro sdiff α
  have hsd_def : sdiff = s0 * cp - c0 * sp := rfl
  have hsd_ne : sdiff ≠ 0 := hsdiff
  have hmul_ne : ∀ a b : F, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun a b ha hb h => by
    have h1 := congrArg (· * (1 / b)) h; grind
  have hρsd_ne : ρ * sdiff ≠ 0 := hmul_ne ρ sdiff hρ hsd_ne
  have hαρ : α * ρ = sp / sdiff := by
    have h1 : α * (ρ * sdiff) = sp := by
      show sp / (ρ * sdiff) * (ρ * sdiff) = sp; grind
    have h2 : (α * ρ) * sdiff = sp := by grind
    grind
  have h1plus : 1 + α * ρ * c0 = (s0 * cp) / sdiff := by
    rw [hαρ]
    have hpoly : sdiff + sp * c0 = s0 * cp := by rw [hsd_def]; grind
    have hmul : (1 + sp / sdiff * c0) * sdiff = s0 * cp := by grind
    grind
  · unfold angSpeed
    rw [angDenom_eq_sum_sq h0 α, hαρ]
    have hpoly_id : (sp + c0 * sdiff) * (sp + c0 * sdiff) + (s0 * s0) * (sdiff * sdiff) = s0 * s0 := by
      rw [hsd_def]
      have hlin : sp + c0 * (s0 * cp - c0 * sp) = s0 * (s0 * sp + c0 * cp) := by grind
      have hlag : (s0 * sp + c0 * cp) * (s0 * sp + c0 * cp) +
                  (s0 * cp - c0 * sp) * (s0 * cp - c0 * sp) =
                  (c0 * c0 + s0 * s0) * (cp * cp + sp * sp) := by grind
      rw [h0, hp] at hlag
      rw [hlin]
      grind
    have hsd2_ne : sdiff * sdiff ≠ 0 := hmul_ne sdiff sdiff hsd_ne hsd_ne
    have hs02_ne : s0 * s0 ≠ 0 := hmul_ne s0 s0 hs0 hs0
    have hden_helper : ∀ (A B C D : F), D ≠ 0 →
        (A + B * D) * (A + B * D) + (C * C) * (D * D) = C * C →
        (A / D + B) * (A / D + B) + C * C = (C * C) / (D * D) := by
      intro A B C D hD hP
      have h1 : (A / D + B) * D = A + B * D := by grind
      have hD2 : D * D ≠ 0 := hmul_ne D D hD hD
      have hmul : ((A / D + B) * (A / D + B) + C * C) * (D * D) = C * C := by
        calc ((A / D + B) * (A / D + B) + C * C) * (D * D)
            = ((A / D + B) * D) * ((A / D + B) * D) + (C * C) * (D * D) := by grind
          _ = (A + B * D) * (A + B * D) + (C * C) * (D * D) := by rw [h1]
          _ = C * C := hP
      have hdiv := congrArg (· * (1 / (D * D))) hmul
      grind
    have hden_eq : (sp / sdiff + c0) * (sp / sdiff + c0) + s0 * s0 =
        (s0 * s0) / (sdiff * sdiff) := hden_helper sp c0 s0 sdiff hsd_ne hpoly_id
    rw [hden_eq]
    have hden_ne : (s0 * s0) / (sdiff * sdiff) ≠ 0 := fun hz =>
      hs02_ne (by have := congrArg (· * (sdiff * sdiff)) hz; grind)
    have hρsd2_ne : ρ * (sdiff * sdiff) ≠ 0 := hmul_ne ρ (sdiff * sdiff) hρ hsd2_ne
    have hρs02_ne : (ρ * s0) * s0 ≠ 0 := hmul_ne (ρ * s0) s0 (hmul_ne ρ s0 hρ hs0) hs0
    -- Pure 4-line denominator-free cancellation (zero Gröbner blowup!)
    let X : F := (s0 * s0) / (sdiff * sdiff)
    let Y : F := ρ * (sdiff * sdiff)
    have hXY : X * Y = (ρ * s0) * s0 := by
      dsimp only [X, Y]
      clear h0 hp hαρ h1plus hpoly_id hden_eq
      have h1 : ((s0 * s0) / (sdiff * sdiff)) * (sdiff * sdiff) = s0 * s0 := by grind
      calc ((s0 * s0) / (sdiff * sdiff)) * (ρ * (sdiff * sdiff))
          = ρ * (((s0 * s0) / (sdiff * sdiff)) * (sdiff * sdiff)) := by grind
        _ = ρ * (s0 * s0) := by rw [h1]
        _ = (ρ * s0) * s0 := by grind
    show ((ρ * s0) / X) * (s0 / Y) = 1
    clear h0 hp hαρ h1plus hpoly_id hden_eq
    have hX_ne : X ≠ 0 := hden_ne
    have hY_ne : Y ≠ 0 := hρsd2_ne
    have h1 : ((ρ * s0) / X) * X = ρ * s0 := by grind
    have h2 : (s0 / Y) * Y = s0 := by grind
    have hmul : (((ρ * s0) / X) * (s0 / Y)) * (X * Y) = (ρ * s0) * s0 := by
      calc (((ρ * s0) / X) * (s0 / Y)) * (X * Y)
          = (((ρ * s0) / X) * X) * ((s0 / Y) * Y) := by grind
        _ = (ρ * s0) * s0 := by rw [h1, h2]
    rw [hXY] at hmul
    have hdiv := congrArg (· * (1 / ((ρ * s0) * s0))) hmul
    grind


/-- Deficit in the squared endpoint envelope, including collinear endpoints. -/
theorem endpoint_deficit (r c : F) :
    (1 + 2 * r * c + r * r)^2 - (1-c*c)*(1-r*r)^2 =
      ((1+r*r)*c + 2*r)^2 := by grind

theorem endpoint_bound (r c : F) :
    (1-c*c)*(1-r*r)^2 ≤ (1 + 2 * r * c + r * r)^2 := by
  have h := endpoint_deficit r c
  have j := sq_nonneg ((1+r*r)*c + 2*r)
  grind

theorem endpoint_attained (r : F) (h : 0 < r) :
    let c := -(2*r)/(1+r*r)
    (-1 : F) ≤ c ∧ c ≤ 1 ∧
      (1-c*c)*(1-r*r)^2 = (1 + 2 * r * c + r * r)^2 := by
  intro c
  have h0 := sq_nonneg r
  have hn : 0 < 1 + r*r := by grind
  have hm := sq_nonneg (1-r)
  have h1 : -1 ≤ c := (le_div_iff hn).mpr (by grind)
  have h2 : c ≤ 1 := (div_le_iff hn).mpr (by grind)
  have hs : c*(1+r*r) = -(2*r) := by dsimp only [c]; grind
  have hx : (1+r*r)*c + 2*r = 0 := by grind
  have eq := endpoint_deficit r c
  rw [hx] at eq
  exact ⟨h1, h2, by grind⟩

theorem energy_share (a b : F) (ha : 0 ≤ a) (hb : 0 < b) :
    (a/b)/(1 + a/b) = a/(a+b) := by
  have h1 : a+b ≠ 0 := by grind
  have h2 : b ≠ 0 := by grind
  have hx : a/b*b=a := by grind
  have h3 : 1+a/b ≠ 0 := by
    intro h
    have := congrArg (· * b) h
    grind
  grind

/-- Any competing grid point is at least one spacing away. -/
theorem nearest_grid (q w d v : F) (_hq : 0 < q)
    (h : absVal d < q/2) (sep : q ≤ absVal (v-w)) :
    absVal ((w+d)-w) < absVal ((w+d)-v) := by
  have he : (w+d)-w = d := by grind
  rw [he]
  have ht := abs_add_le (-((w+d)-v)) d
  rw [abs_neg, show -((w+d)-v)+d=v-w by grind] at ht
  have h2 : 0 < (2:F) := by grind
  have hd := (lt_div_iff h2).mp h
  grind
end FormalProofs.Paper2
