import CoulombR12.Initial.Forecast

/-! A uniform outer measure estimate for a finite covering,
and summation with a subpower loss. -/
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

theorem combine {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    {U : Set X} {E : ι → Set X} {I : Finset ι}
    (sub : U ⊆ ⋃ j ∈ I, E j)
    (h : ∀ j ∈ I, ν (E j) ≠ ⊤ ∧ ν.real (E j) ≤ C) :
    ν U ≠ ⊤ ∧ ν.real U ≤ (I.card:ℝ) * C := by
  have m : ν (⋃ j ∈ I, E j) < ⊤ :=
    measure_biUnion_lt_top I.finite_toSet (fun j g => (h j g).1.lt_top)
  refine ⟨((measure_mono sub).trans_lt m).ne,?_⟩
  exact ((measureReal_mono sub m.ne).trans (measureReal_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum (fun j g => (h j g).2)).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

theorem absorb_bins (C b ψ : ℝ) (cp : 0 ≤ C) (h : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((bins n ψ).card:ℝ) * (C * (n:ℝ)^(b+η/2)) ≤ (n:ℝ)^(b+η) := by
  have hp : 0 < η/4 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (bin_count ψ hp),
    Subpower.const C _ hp,eventually_gt_atTop 0] with n size k nz
  have p : 0 < (n:ℝ) := by exact_mod_cast nz
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul size k cp (by positivity))
    (by positivity : 0 ≤ (n:ℝ)^(b+η/2))).trans_eq ?_
  rw [← Real.rpow_add p,← Real.rpow_add p]
  congr 1
  ring

theorem sum_shells {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {U : Set X} {E : ℝ → Set X} (n : 0 < N)
    (sub : U ⊆ ⋃ i ∈ bins N ψ, E (dyad (cutoff N ψ) i))
    (h : ∀ Q, cutoff N ψ ≤ Q → Q ≤ 1 → ν (E Q) ≠ ⊤ ∧ ν.real (E Q) ≤ C) :
    ν U ≠ ⊤ ∧ ν.real U ≤ ((bins N ψ).card:ℝ)*C := by
  exact combine sub (fun _ hi => h _ (bin_spec n hi).1 (bin_spec n hi).2)

end
end CoulombR12.Initial
