import CoulombR12.Initial.Payment
import CoulombR12.Initial.Measurable

/-! The conditional integral includes the singular 1/Q cost. The good
parent hypothesis is preserved until this particular integral is taken. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}


theorem slice_meas (F : FlowData a T) (N ψ Q : ℝ) (m : MeasurableSet K) :
    MeasurableSet (slice F N ψ K Q) :=
  (forecast_meas F N ψ m).inter ((measurableSet_le measurable_const (speed_meas N)).inter
    (measurableSet_lt (speed_meas N) measurable_const))

theorem reciprocal_meas (N : ℝ) (z : PhasePoint) : Measurable (reciprocal N z) :=
  ((speed_meas N).comp (measurable_id.prodMk (measurable_const (a:=z)))).inv.ennreal_ofReal

def promise (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) (z : PhasePoint) :=
  {w | (w,z) ∈ forecast F N ψ K}

theorem promise_meas (F : FlowData a T) (N ψ : ℝ) (m : MeasurableSet K) (z : PhasePoint) :
    MeasurableSet (promise F N ψ K z) :=
  (measurable_id.prodMk measurable_const) (forecast_meas F N ψ m)

theorem weighted_cost (F : FlowData a T) (rh : 1 ≤ R) (pp : 0 < ψ) (small : ψ ≤ ud)
    (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {K K' : Set PhasePoint} {L D : ℝ} {k : ℕ} {z : PhasePoint},
      MeasurableSet K → K ⊆ closedBall 0 R → Parent F K K' L D k n z →
      (∫⁻ w in promise F n ψ K z, reciprocal n z w ∂law F.extended) ≤
        ENNReal.ofReal ((n:ℝ)^(saved ψ + η)) := by
  have nn := mul_nonneg F.extended.hCf.le (price_nn F R)
  filter_upwards [branch_bound F rh pp small,tendsto_natCast_atTop_atTop.eventually
      (bin_count ψ (half_pos ep)),Subpower.const (F.extended.Cf * price F R) _ (half_pos ep),
      eventually_ge_atTop (1:ℕ)] with n x count fee hn K K' L D k z m kr par
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le nl
  have sub : promise F n ψ K z ⊆ ⋃ i ∈ bins n ψ, branch F n ψ K (dyad (cutoff n ψ) i) z := by
    intro w hw
    obtain ⟨i,a,b⟩ := mem_iUnion₂.mp (dyadic_cover F K nl pp (show (w,z) ∈ _ from hw))
    exact mem_iUnion₂.mpr ⟨i,a,b⟩
  refine (finite_lintegral (C:=F.extended.Cf * (price F R * (n:ℝ)^(saved ψ)))
    (reciprocal_meas n z) (promise_meas F n ψ m z)
    (fun _ => (measurable_id.prodMk measurable_const) (slice_meas F _ _ _ m)) sub ?_).trans ?_
  · intro i hi
    obtain ⟨l,t⟩ := bin_spec np hi
    obtain ⟨a,b⟩ := x kr par _ l t
    exact cost_reciprocal F.extended _ ((cutoff_pos np ψ).trans_le l) a b (fun _ h => h.2.1)
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc F.extended.Cf,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul count fee nn (by positivity))
      (by positivity : 0 ≤ (n:ℝ)^(saved ψ))).trans_eq ?_
    rw [← Real.rpow_add np,← Real.rpow_add np]
    congr 1
    ring

theorem probability_of_weight (B : IntervalBackground) (n : 0 < N) (z : PhasePoint)
    (F : FlowData a T) (ψ : ℝ) (K : Set PhasePoint) (m : MeasurableSet K) :
    (law B) (promise F N ψ K z) ≤
      ∫⁻ w in promise F N ψ K z, reciprocal N z w ∂law B := by
  have c := cutoff_pos n ψ
  rw [← setLIntegral_one]
  apply setLIntegral_mono' (promise_meas F N ψ m z)
  intro w hw
  have a : 0 < speed N w z := c.trans hw.2.2.1
  exact ENNReal.one_le_ofReal.mpr ((one_le_inv₀ a).mpr (min_le_left ..))

end
end CoulombR12.Initial
