import CoulombR12.InitialMarks.Branch

/-! Integrate the adjacent forecast leaf with its parent fixed on the regular set. Only one logarithm is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

def far (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) (z : PhasePoint) :=
  {w | (w,z) ∈ forecast F N ψ K}

lemma far_meas (F : FlowData a T) (N ψ : ℝ) (h : MeasurableSet K) (z : PhasePoint) :
    MeasurableSet (far F N ψ K z) :=
  (measurable_id.prodMk measurable_const) (forecast_meas F N ψ h)

def forecastFee (F : FlowData a T) :=
  F.extended.Cf * (binFee * price F F.c₀)

lemma forecast_nn (F : FlowData a T) : 0 ≤ forecastFee F :=
  mul_nonneg F.extended.hCf.le (mul_nonneg binFee_pos.le (price_nn ..))

theorem conditional (F : FlowData a T) (g : fineMark ψ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K K' : Set PhasePoint} {L D : ℝ} {k : ℕ} {z : PhasePoint},
      K ⊆ closedBall 0 F.c₀ → MeasurableSet K → Parent F K K' L D k n z →
      (law F.extended).real (far F n ψ K z) ≤ forecastFee F * Real.log n * scale n ψ := by
  filter_upwards [branch F F.hc₀ g.1 g.small,eventually_ge_atTop 3]
    with n b h K K' L D k z small mk good
  have n3 : 3 ≤ (n:ℝ) := by exact_mod_cast h
  have np : 0 < (n:ℝ) := by linarith
  have sub : far F n ψ K z ⊆
      ⋃ i ∈ bins n ψ, Initial.branch F n ψ K (dyad (cutoff n ψ) i) z := by
    intro w hw
    obtain ⟨i,hi,l⟩ := mem_iUnion₂.mp (dyadic_cover F K
      (by linarith : 1 ≤ (n:ℝ)) g.1 (show (w,z) ∈ forecast F n ψ K from hw))
    exact mem_iUnion₂.mpr ⟨i,hi,l⟩
  obtain ⟨m,v⟩ := sum_shells (E:=fun Q => Initial.branch F n ψ K Q z) np sub (b small good)
  refine (Initial.density F.extended (far_meas F n ψ mk z) m).trans ?_
  have f := v.trans (mul_le_mul_of_nonneg_right (bin_log n3 ψ)
    (mul_nonneg (price_nn ..) (scale_pos np ψ).le))
  exact (mul_le_mul_of_nonneg_left f F.extended.hCf.le).trans (le_of_eq
    (by unfold forecastFee;ring))

end
end CoulombR12.InitialMarks
