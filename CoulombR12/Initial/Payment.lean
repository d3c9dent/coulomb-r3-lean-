import CoulombR12.Initial.Saving

/-! Integrating the reciprocal scale on one dyadic leaf. -/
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


def reciprocal (N : ℝ) (z : PhasePoint) (w : PhasePoint) :=
  ENNReal.ofReal (speed N w z)⁻¹

theorem cost_reciprocal (B : IntervalBackground) (C : ℝ) (q : 0 < Q)
    (g : volume U ≠ ⊤) (m : volume.real U ≤ C * Q) (l : ∀ w ∈ U, Q ≤ speed N w z) :
    (∫⁻ w in U, reciprocal N z w ∂law B) ≤ ENNReal.ofReal (B.Cf*C) := by
  have a := (one_volume B g).trans (mul_le_mul_of_nonneg_left m B.hCf.le)
  refine le_trans (b:=∫⁻ _ in U, ENNReal.ofReal Q⁻¹ ∂law B)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const
      (show Measurable (fun w : PhasePoint => speed N w z) by unfold speed gap; fun_prop))
      |>.filter_mono (ae_mono (Measure.restrict_mono (show U ⊆ {w | Q ≤ speed N w z} from
        fun w hw => l w hw) le_rfl))] with w h
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ q h)
  · rw [setLIntegral_const,← ofReal_measureReal (measure_ne_top (law B) U),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left a (inv_nonneg.mpr q.le)).trans_eq
      (by field_simp))

theorem finite_lintegral {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    {U : Set X} {E : ι → Set X} {I : Finset ι} {f : X → ℝ≥0∞}
    (mf : Measurable f) (mu : MeasurableSet U) (m : ∀ i, MeasurableSet (E i))
    (sub : U ⊆ ⋃ j ∈ I, E j)
    (h : ∀ j ∈ I, (∫⁻ x in E j, f x ∂ν) ≤ ENNReal.ofReal C) :
    (∫⁻ x in U, f x ∂ν) ≤ ENNReal.ofReal ((I.card:ℝ)*C) := by
  rw [← lintegral_indicator mu]
  apply le_trans (b:=∫⁻ x, ∑ i ∈ I, (E i).indicator f x ∂ν)
  · refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ U
    · obtain ⟨j,mj,y⟩ := mem_iUnion₂.mp (sub hx)
      rw [indicator_of_mem hx]
      exact (indicator_of_mem y f).symm.le.trans
        (Finset.single_le_sum (f:=fun i => (E i).indicator f x) (fun _ _ => bot_le) mj)
    · rw [indicator_of_notMem hx]; exact bot_le
  · rw [lintegral_finsetSum _ (fun j _ => mf.indicator (m j))]
    refine (Finset.sum_le_sum (fun j hj => (lintegral_indicator (m j) f).le.trans (h j hj))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

end
end CoulombR12.Initial
