import CoulombR12.Directional.Energy

/-! The directional Rayleigh quotient and its exact sign characterizations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {u v₀ v₁ : ℝ → R3}
attribute [local irreducible] m

def quotients (P : Density T) (S : ℝ) : Set ℝ :=
  {x | ∃ u : ℝ → R3, Trial u S ∧ 0 < kinetic u S ∧ x = action P u S / kinetic u S}

/-- The constant c_S of condition (D), with nonzero H¹₀ tests. -/
def constant (P : Density T) (S : ℝ) := sInf (quotients P S)

def Nonnegative (P : Density T) (S : ℝ) :=
  ∀ u : ℝ → R3, Trial u S → 0 ≤ action P u S

def Negative (P : Density T) (S : ℝ) :=
  ∃ u : ℝ → R3, Trial u S ∧ action P u S < 0

theorem bdd (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) : BddBelow (quotients P S) := by
  refine ⟨1-P.M*S^2,?_⟩
  rintro _ ⟨u,h,k,rfl⟩
  exact (le_div_iff₀ k).mpr (action_lower h.toSquare P hs i)

theorem inequality (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) (h : Trial u S) :
    constant P S * kinetic u S ≤ action P u S := by
  rcases (kinetic_nn u hs).eq_or_lt with e|k
  · simpa [← e] using action_lower h.toSquare P hs i
  exact (le_div_iff₀ k).mp (csInf_le (bdd P hs i) ⟨u,h,k,rfl⟩)

theorem nonnegative_iff (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    0 ≤ constant P S ↔ Nonnegative P S := by
  constructor
  · exact fun c u h => (mul_nonneg c (kinetic_nn _ hs)).trans (inequality P hs i h)
  intro h
  rcases (quotients P S).eq_empty_or_nonempty with e|g
  · simp [constant,e]
  apply le_csInf g
  rintro _ ⟨u,t,k,rfl⟩
  exact div_nonneg (h u t) k.le

theorem negative_iff (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    constant P S < 0 ↔ Negative P S := by
  rw [← not_le,nonnegative_iff P hs i]
  simp [Nonnegative,Negative]

theorem short_interval (P : Density T) (hs : 0 ≤ S) (i : S ≤ T)
    (e : P.M*S^2 ≤ 1) : Nonnegative P S :=
  fun _ h => (mul_nonneg (sub_nonneg.mpr e) (kinetic_nn _ hs)).trans
    (action_lower h.toSquare P hs i)

end
end CoulombR12.Directional
