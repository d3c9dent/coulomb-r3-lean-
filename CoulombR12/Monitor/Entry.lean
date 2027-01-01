import CoulombR12.Returns.Selected
import CoulombR12.Monitor.Tests

/-! Intersecting the initial and probe events without any product
restart. The amplitude for the probes is allowed to depend on β,γ. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}


open Initial
open Stop (Decay)
open Returns
variable {W : Weights}

lemma probes (B : IntervalBackground) (β : ℝ) (p : 0 < γ) (q : γ < 1/20) :
    ∃ c, 0 < c ∧ High B (fun _ => tested B β γ c) := by
  obtain ⟨c,h,l,v⟩ := proposition_1_3.{0} B.toVlasovBackground (bulkKStar β) γ p q
  refine ⟨c,h,High.success (Decay.exponential p) ?_⟩
  filter_upwards [eventually_ge_atTop l,eventually_gt_atTop (1:ℕ)] with n m e
  exact v n m (trial B n) _ (Stop.dyadic_count e p q) _ (dyadicScale_mem_scaleRange e p.le)

structure Entry (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (b : ℝ) (y : State n) : Prop where
  free : y ∈ Particles.safe 0
  start : Graph.Start (background F) r r.c u.ψ (trial F.extended n) y
  clear : clean F r u b y
  away : Initial.separated y

theorem entries (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (hw : Admissible W F.toDensity) (p : limits F r u) (bp : 0 < b)
    (q : High F.extended (fun _ => tested F.extended r.β r.γ r.c)) :
    High F.extended (fun _ => Entry F r u b) := by
  refine ((together r q u.pp).both (proposition_start F r u hw p bp)).mono ?_
  refine Eventually.of_forall fun n y z => ?_
  obtain ⟨⟨s,_,v,P,o⟩,j⟩ := z
  exact ⟨o.input ▸ o.physical.initial,s,j,v⟩

theorem has_floor (_p : limits F r₁ u) : ∃ b, 0 < b ∧ Scales.Floor r₁ b :=
  Scales.floor_exists r₁

end
end CoulombR12.Monitor
