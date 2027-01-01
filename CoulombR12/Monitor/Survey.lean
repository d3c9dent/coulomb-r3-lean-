import CoulombR12.Monitor.Clock
import CoulombR12.Monitor.Tests

/-! All collision-free samples. Only the time parameters of the
ATG family enter the physical test integrals below. -/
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


structure Survey (F : FlowData a T) (u : Graph.Settings) (Q : Free n → GroupSystem n) : Prop where
  hn : 3 ≤ n
  bar : u.Tbar ≤ T
  orbit : ∀ x, Strong.IsOrbit F.extended x.val T (Q x)

theorem survey (F : FlowData a T) (u : Graph.Settings) (hn : 3 ≤ n) (ub : u.Tbar ≤ T) :
    ∃ Q₀ : Free n → GroupSystem n, Survey F u Q₀ := by
  have z (x : Free n) : ∃ P, Strong.IsOrbit F.extended x.val T P := by
    apply physical_exists (trial F.extended n) x.val (by omega) _ ⟨F.origin.2,le_rfl⟩
    intro i j h
    exact sub_ne_zero.mp (norm_pos_iff.mp (x.property i j h))
  obtain ⟨f,g⟩ := Classical.axiomOfChoice z
  exact ⟨f,hn,ub,g⟩

namespace Survey
variable (h : Survey F u Q₀)
include h
def param (h : Survey F u Q₀) : ExtendedBackground :=
  clock (a:=u.Tbar) (T:=T) ⟨F.toDensity,u.tp,h.bar,F.hT⟩

theorem one (x : Free n) : (Q₀ x).cls = fun _ => 0 := (h.orbit x).physical.one
theorem size (x : Free n) : (Q₀ x).N = n := (h.orbit x).physical.size
theorem setup (x : Free n) : Setup (Q₀ x) :=
  ⟨⟨(h.orbit x).physical.zero,by rw [h.size]; exact_mod_cast h.hn⟩,h.size x⟩

theorem family : Stop.Family h.param u.A Q₀ := by
  have e : (fun x => history (Q₀ x) 0) = Subtype.val := funext fun x => (h.orbit x).input
  have v : (fun x => (Q₀ x).t₁) = (fun _ => T) := funext fun x => (h.orbit x).finish
  exact ⟨⟨h.hn,fun x => (h.orbit x).physical,fun x => (h.orbit x).finish.le,
    by rw [e]; exact measurable_subtypeVal,by rw [v]; exact measurable_const⟩,
    fun x => (h.orbit x).finish,u.ap⟩

lemma mark (v : Fixed e₀) :
    Known (fun x => marked (background F) u.ψ (e₀ x)) := by
  obtain ⟨i,j,l,r⟩ := v
  have m (i : Fin n) : Measurable fun x : Free n => x.val i :=
    (measurable_pi_apply i).comp measurable_subtypeVal
  refine Known.congr (s:=fun x : Free n =>
    Marks.mark (background F) n u.ψ (x.val i) (x.val j))
    ((m i).prodMk (m j) (Initial.marked_meas F (n:ℝ) u.ψ)) ?_
  intro x
  rw [marked,h.size,l,r,Marks.init (h.orbit x),Marks.init (h.orbit x)]
  rfl

lemma local_detect (r : Coordinates.Range) :
    Detect T fun x => localHit r T u.Tbar u.A (Q₀ x) :=
  Detect.any fun i _ => (h.family.pair_hit (Scales.params r i)).either (h.family.interval _)

lemma physical (v : Fixed e₀) :
    Gauge T fun x => Graph.realMass (background F) u (e₀ x) := h.family.moneyG v

lemma start_scale (v : Fixed e₀) :
    Measurable fun x => (e₀ x).initialScale := h.family.scale_init v

lemma numbers : Measurable fun x => (Q₀ x).N := h.family.number

end Survey
end
end CoulombR12.Monitor
