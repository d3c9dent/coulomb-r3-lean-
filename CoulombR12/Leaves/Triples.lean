import CoulombR12.Leaves.Wedge

/-! Ordered triples. The conditional bound is used exactly once. -/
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

def crowded (E : Set Pair) (f : Pair → ℝ≥0∞) (n : ℕ) :=
  {y : State n | ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (y j,y i) ∈ E ∧ 1 ≤ f (y l,y i)}

theorem crowded_bound (g : Leaves.Kernel (law B)) (m : MeasurableSet E) (n : ℕ) :
    samples B (Fin n) (crowded E g.f n) ≤
      (n:ℝ≥0∞)^3 * (g.price * ((law B).prod (law B)) E) := by
  conv_rhs => rw [← Fintype.card_fin n,pow_succ' _ 2,sq,mul_assoc,mul_assoc]
  unfold crowded
  apply Start.any_le
  intro i
  apply Start.any_le
  intro j
  apply Start.any_le
  intro l
  by_cases t : i ≠ j ∧ i ≠ l ∧ j ≠ l
  · refine le_trans (measure_mono ?_) (wedge g m t.1 t.2.1 t.2.2)
    exact fun y h => h.2.2.2
  · have e : {y : State n | i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (y j,y i) ∈ E ∧ 1 ≤ g.f (y l,y i)} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => t ⟨h.1,h.2.1,h.2.2.1⟩
    rw [e,measure_empty]; exact bot_le

theorem three_power (np : 0 < (n:ℝ)) :
    (n:ℝ≥0∞)^3 * ((ENNReal.ofReal ((n:ℝ)^(-1-ud)) + ENNReal.ofReal ((n:ℝ)^(-1-ud))) *
       ENNReal.ofReal ((n:ℝ)^(-2+61*ψ))) =
       ENNReal.ofReal (2 * (n:ℝ)^(-(ud-61*ψ))) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← two_mul,mul_assoc (2:ℝ),mul_left_comm _ (2:ℝ),← Real.rpow_natCast,
    ← Real.rpow_add np,← Real.rpow_add np]
  push_cast
  ring_nf
end
end CoulombR12.Initial
