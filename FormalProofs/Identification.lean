import FormalProofs.Common
/-! Finite counterexamples and scope checks for the identification paper. -/
namespace FormalProofs.Identification

/-- A single three-vertex hyperedge is proper when its vertices are not all
monochromatic. The corresponding empty pairwise graph admits a constant code. -/
def splitTriple {C : Type} (g : Fin 3 → C) : Prop :=
  ¬ (g 0 = g 1 ∧ g 1 = g 2)

theorem triple_needs_two_colors :
    (∀ g : Fin 3 → Unit, ¬ splitTriple g) ∧
    (∃ g : Fin 3 → Bool, splitTriple g) ∧
    (∃ g : Fin 3 → Unit, ∀ i j : Fin 3, False → g i ≠ g j) := by
  refine ⟨?_, ⟨fun i => i.val == 0, ?_⟩, ⟨fun _ => (), by grind⟩⟩
  · intro g bad
    apply bad
    exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
  · unfold splitTriple
    decide

/-- A cache operation returns the new state followed by its visible response.
The write stores a hidden candidate bit but returns the same acknowledgement.
The read echoes the stored state. -/
inductive Probe where
  | write
  | read

def query (candidate cache : Bool) : Probe → Bool × Bool
  | .write => (candidate, false)
  | .read => (cache, cache)

def observe (candidate : Bool) (x y : Probe) : Bool × Bool :=
  let first := query candidate false x
  (first.2, (query candidate first.1 y).2)

def collision (x y : Probe) : Prop := observe true x y = observe false x y

/-- An order-insensitive predicate cannot describe both orders. -/
theorem stateful_order_counterexample :
    collision .read .write ∧ ¬ collision .write .read ∧
    ¬ ∃ rel : Probe → Probe → Prop,
      (∀ x y, rel x y ↔ rel y x) ∧ (∀ x y, rel x y ↔ collision x y) := by
  have h : collision .read .write := rfl
  have hn : ¬ collision .write .read := by
    unfold collision observe query
    decide
  refine ⟨h, hn, ?_⟩
  rintro ⟨rel, symm, he⟩
  exact hn ((he _ _).mp ((symm _ _).mp ((he _ _).mpr h)))

/-- Marginal overlap is insufficient for a joint collision with coupled errors.
The two feasible observation sets are the Boolean diagonal and antidiagonal. -/
theorem coupled_observations_counterexample :
    (∀ x : Bool, (∃ y : Bool, x = y) ∧ (∃ y : Bool, x ≠ y)) ∧
    (∀ y : Bool, (∃ x : Bool, x = y) ∧ (∃ x : Bool, x ≠ y)) ∧
    ¬ (∃ x y : Bool, (x = y) ∧ (x ≠ y)) := by
  decide

/-- Dimension one, unit gain and epsilon one. These are the squared
normalized amplitudes at inputs one and two, respectively. -/
theorem positive_epsilon_scale_counterexample :
    ((1:Rat)*1)/(1*1+1) = 1/2 ∧
    ((2:Rat)*2)/(2*2+1) = 4/5 ∧
    (1:Rat)/2 < 4/5 := by
  grind

/-- With one output per row and feedback weights (0,1), the gate
on the first row contributes nothing even if it is bounded below. -/
theorem inactive_positive_row {F : Type} [OrderedField F] (gPos gNeg : F)
    (hPos : 1/2 ≤ gPos) (hNeg : 0 ≤ gNeg) (hSmall : gNeg < 1/2) :
    1/2 ≤ gPos ∧
    (gPos * 0) * (gPos * 0) + (gNeg * 1) * (gNeg * 1) = gNeg*gNeg ∧
    gNeg*gNeg < (1/2 : F)*(1/2) := by
  have h := OF.mul_lt_mul_of_pos_right hSmall (show (0:F)<1/2 by grind)
  have h2 := OF.mul_le_mul_of_nonneg_left (show gNeg ≤ 1/2 by grind) hNeg
  grind

/-- Error norm and amplification factor have different units. -/
theorem noisy_diagonal_arithmetic :
    ((1:Rat)/1000) / (1/1000000) = 1000 ∧
    ((1:Rat)/1000000)⁻¹ = 1000000 := by
  grind

end FormalProofs.Identification
