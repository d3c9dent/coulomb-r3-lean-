import CoulombR12.ExactScales.Positive
import CoulombR12.IntervalEvent.Hit

/-! The unit lower bound in eq:intervalcharge on the actual window, before the separate discard of small neighbours. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

open CoulombR3.Section3 Passages Passages.Angles IntervalEvent
variable {k : ℕ} {P : GroupSystem k} {e : LocalEdge P}
  {t₁ t₂ T : ℝ} {A : Graph.Settings} {F : FlowData a T} {w : LocalTestParams}

theorem intervalcharge (kn : 0 < k) (h0 : P.t₀ = 0) (l : Hit F A w t₁ t₂ e) :
    let U := {t : ℝ | |t - centre e| ≤ 2*(k:ℝ)^(-w.nu)}
    1 ≤ ∑ f ∈ e.neighbors, (k:ℝ)^(10*w.chi) *
      P.D_int f.left f.right (U ∩ Ioc 0 P.t₁) := by
  intro U
  have sub : slice t₁ t₂ ⊆ U ∩ Ioi 0 := fun t ht => ⟨l.near _ ht.1,ht.2⟩
  have me : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  rw [←Finset.mul_sum]
  have np : 0 < (k:ℝ) := by exact_mod_cast kn
  have z : (k:ℝ)^(10*w.chi) * (k:ℝ)^(-10*w.chi) = 1 := by
    rw [←Real.rpow_add np,show 10*w.chi + -10*w.chi = 0 by ring,Real.rpow_zero]
  refine z.ge.trans (mul_le_mul_of_nonneg_left (l.paid.trans ?_) (by positivity))
  apply Finset.sum_le_sum
  intro f hf
  rw [←physical f A.Tbar h0 me]
  let : IsFiniteMeasure (f.dStar A.Tbar) := ⟨lt_top_iff_ne_top.mpr (f.dStar_finite h0)⟩
  exact measureReal_mono sub

end
end CoulombR12.ExactScales
