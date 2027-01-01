import CoulombR12.Initial.Sample

/-! Countable covers of exceptional initial data. The cells need
neither disjointness nor a measurable choice of the dyadic index. -/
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

theorem cover_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {U : Set X} {E : ℕ → Set X} {q : ℕ → ℝ}
    (a : U ⊆ ⋃ k, E k) (m : ∀ k, μ.real (E k) ≤ q k) (h : Summable q) :
    μ.real U ≤ ∑' k, q k := by
  have p := fun k => measureReal_nonneg.trans (m k)
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg p)
  rw [ENNReal.ofReal_tsum_of_nonneg p h]
  exact ((measure_mono a).trans (measure_iUnion_le _)).trans
    (tsum_le_tsum (fun k => (ofReal_measureReal (measure_ne_top _ _)).ge.trans
      (ENNReal.ofReal_le_ofReal (m k))))

theorem geometric_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {U : Set X} {E : ℕ → Set X}
    (a : U ⊆ ⋃ k, E k) (m : ∀ k, μ.real (E k) ≤ C * (1/8:ℝ)^k) :
    μ.real U ≤ C * (8/7) := by
  have g := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/8 by norm_num)
    (show (1/8:ℝ) < 1 by norm_num)
  exact (cover_cost a m (g.mul_left C).summable).trans_eq
    ((g.mul_left C).tsum_eq.trans (by norm_num))

end
end CoulombR12.Initial
