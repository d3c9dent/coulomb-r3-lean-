import CoulombR12.Initial.Unconditional
import CoulombR12.Leaves.Algebra

/-! Delete the adjacent leaf first. The other edge is a genuine
two-label event and is paid at the integrated pair probability. -/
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

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

variable {l : Fin n}

theorem wedge (g : Leaves.Kernel (law B)) (m : MeasurableSet E)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    samples B (Fin n) {y | (y j,y i) ∈ E ∧ 1 ≤ g.f (y l,y i)} ≤
      g.price * ((law B).prod (law B)) E := by
  let A : Set (State n) := {y | (y j,y i) ∈ E}
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have ma : MeasurableSet A := ((measurable_pi_apply j).prodMk (measurable_pi_apply i)) m
  have mf : Measurable f := measurable_const.indicator ma
  have mg : Measurable fun y : State n => g.f (y l,y i) :=
    g.meas.comp ((measurable_pi_apply l).prodMk (measurable_pi_apply i))
  have p : (∫⁻ y, f y ∂samples B (Fin n)) = ((law B).prod (law B)) E := by
    unfold f
    rw [lintegral_indicator ma,setLIntegral_one]
    exact (pair B ij.symm).measure_preimage m.nullMeasurableSet
  have u : (∫⁻ y, g.f (y l,y i) * f y ∂samples B (Fin n)) ≤
      g.price * (∫⁻ y, f y ∂samples B (Fin n)) := by
    apply g.leaf il.symm mf
    intro y w
    simp [f,A,indicator,il,jl]
  rw [← p]
  refine le_trans ?_ u
  have mm : MeasurableSet {y : State n | (y j,y i) ∈ E ∧ 1 ≤ g.f (y l,y i)} :=
    ma.inter (measurableSet_le measurable_const mg)
  rw [← setLIntegral_one,← lintegral_indicator mm]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : (y j,y i) ∈ E ∧ 1 ≤ g.f (y l,y i)
  · rw [indicator_of_mem (show y ∈ {x : State n | (x j,x i) ∈ E ∧ 1 ≤ g.f (x l,x i)}
      from h),show f y = 1 from indicator_of_mem (show y ∈ A from h.1) _,mul_one]
    exact h.2
  · rw [indicator_of_notMem (show y ∉ {x : State n | (x j,x i) ∈ E ∧ 1 ≤ g.f (x l,x i)} from h)]
    exact bot_le
end
end CoulombR12.Initial
