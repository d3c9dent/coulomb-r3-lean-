import CoulombR12.Monitor.Jump

/-! Borel detection for the five R12 encounter tests. -/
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

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}

namespace Survey
variable (h : Survey F u Q₀)
include h


theorem pair_test (Λ : Finset ℝ) (i : Pairs n) :
    Detect T (fun x => occurs (background F) u.Tbar u.A u.ψ u.ε Λ (asEdge (h.one x) i)) := by
  let e := fun x => asEdge (h.one x) i
  have f : Fixed e := fixed_pair h.one i
  let ℓ := cell T (background F).L0
  have y := cell_spec (F.ha.trans_le F.haT) (background F).hL0
  have p : 0 < ℓ := y.1
  have s : ℓ ≤ T := by unfold ℓ; linarith [y.1,y.2.1]
  have a : Detect T (fun x => onMark (e x) T u.Tbar u.A u.ψ ℓ Λ) :=
    (h.big i _).either (Detect.any fun ν _ =>
      ((Gauge.fixed (h.numbers.pow_const _)).le (h.peak_read f)).both (h.secondary_detect f p s _))
  have b : Detect T (fun x => noMark (e x) T u.Tbar u.A u.ψ ℓ) :=
    ((h.big i _).both (h.secondary_detect f p s _)).either
      ((h.double_detect f p s _).either ((h.adjacent i _).both (h.double_detect f p s _)))
  have c := (h.signal_read f).le (Gauge.fixed (measurable_const.mul (h.start_scale f))
    (a:=fun x => u.ε * (e x).initialScale))
  exact ((Detect.known (h.mark f)).both a).either ((Detect.known (h.mark f).neg).both (c.both b))

theorem encounter (Λ : Finset ℝ) :
    Detect T (fun x t => ∃ e : LocalEdge (Q₀ x),
      occurs (background F) u.Tbar u.A u.ψ u.ε Λ e t) := by
  refine (Detect.some (h.pair_test Λ)).congr ?_
  intro x t _
  constructor
  · rintro ⟨i,q⟩
    exact ⟨_,q⟩
  rintro ⟨e,q⟩
  exact ⟨⟨e.val,e.property.1⟩,q⟩

end Survey
end
end CoulombR12.Monitor
