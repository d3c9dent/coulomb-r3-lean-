import CoulombR12.RetainedForce.Component

/-! A countable test including both endpoints, even when the segment degenerates to one point. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

def clip (s t u : ℝ) := max (min s t) (min (max s t) u)

lemma mem (s t u : ℝ) : clip s t u ∈ uIcc s t :=
  ⟨le_max_left ..,max_le (min_le_max ..) (min_le_left ..)⟩

lemma fix (h : u ∈ uIcc s t) : clip s t u = u := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

lemma rational : t ∈ keep K s c p q ↔ ∀ r : ℚ, clip s t r ∈ safe K s c p q := by
  refine seg.trans ⟨fun h r => h (mem ..),?_⟩
  intro h u hu
  have f : Continuous (clip s t) := by unfold clip;fun_prop
  have j : clip s t u ∈ safe K s c p q :=
    Rat.denseRange_cast.induction_on u ((safe_closed K s c p q).preimage f) h
  rwa [fix hu] at j

end
end CoulombR12.RetainedForce
