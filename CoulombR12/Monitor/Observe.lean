import CoulombR12.Monitor.First
import CoulombR12.Monitor.Entry

/-! Realization on an arbitrary Borel subset of the initial event.
A restricted observation can retain further necessary conditions. -/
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

variable {S : Set (State n)} {h : Survey F u Q₀} {R : h.Record r₁ D Z Λ w}


structure Observation (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (w : Targets) (b : ℝ) (S : Set (State n)) where
  meas : MeasurableSet S
  τ : State n → ℝ
  clock : Measurable τ
  hn : 3 ≤ n
  good : ∀ z : S, Entry F r u b z.val
  paths : S → GroupSystem n
  hc : ∀ z, (paths z).cls = fun _ => 0
  stop : ∀ z, τ z.val = (paths z).t₁
  first : ∀ z, Stopped F r u D Z Λ w hn (hc z) ⟨z.val,(good z).free⟩
  known : Known fun z => fires F r u D Z Λ w hn (hc z) ⟨z.val,(good z).free⟩ (paths z).t₁

theorem observe (m : MeasurableSet S) (z : ∀ x : S, Entry F r₁ u b x.val)
    (hw : w.Valid) (ub : u.Tbar ≤ T) (fl : Scales.Floor r₁ b) (hn : 3 ≤ n) (D Z : ℝ)
    (Λ : Finset ℝ) : Nonempty (Observation F r₁ u D Z Λ w b S) := by
  obtain ⟨q,h⟩ := survey F u hn ub
  obtain ⟨R⟩ := h.record_exists r₁ D Z Λ hw
  let f (x : S) : Free n := ⟨x.val,(z x).free⟩
  have mf : Measurable f := measurable_subtypeVal.subtype_mk
  let τ (x : State n) := if hx : x ∈ S then R.date (f ⟨x,hx⟩) else 0
  have k : Measurable τ := (R.meas.comp mf).dite (g:=fun _ => 0) measurable_const m
  refine ⟨m,τ,k,hn,z,fun x => R.prefixAt (f x),fun x => h.one (f x),?_,?_,?_⟩
  · intro x
    change τ x.val = R.date (f x)
    simp only [τ,dite_eq_left x.property]
  · intro x
    exact R.stopped (x:=f x) (z x).clear fl
  exact (R.detected.comp mf).congr fun x => (R.attained (f x)).symm

namespace Observation
variable (o : Observation F r₁ u D Z Λ w b S)

def sample (z : S) : Free n := ⟨z.val,(o.good z).free⟩
def hit (z : S) := fires F r₁ u D Z Λ w o.hn (o.hc z) (o.sample z) (o.paths z).t₁
def event := Subtype.val '' {z | o.hit z}
theorem measurable : MeasurableSet o.event :=
  (MeasurableEmbedding.subtypeVal o.meas).measurableSet_image' o.known
theorem mem_event (z : S) : z.val ∈ o.event ↔ o.hit z :=
  ⟨by rintro ⟨x,h,e⟩; exact (Subtype.ext e : x = z) ▸ h,fun v => ⟨z,v,rfl⟩⟩
theorem done (z : S) (g : z.val ∉ o.event) :
    Strong.complete F.extended r₁ u D Z Λ z.val :=
  (o.first z).complete (o.good z).start (fun v => g ((o.mem_event z).mpr v))

theorem initial (z : S) : history (o.paths z) 0 = z.val := (o.first z).orbit.input
theorem paths_borel (ub : u.Tbar ≤ T) :
    Paths (Monitor.clock (a:=u.Tbar) (T:=T) ⟨F.toDensity,u.tp,ub,F.hT⟩) o.paths :=
  ⟨o.hn,fun z => (o.first z).orbit.physical,fun z => (o.first z).first.mem.2,
    by simp only [o.initial]; exact measurable_subtypeVal,
    by simp only [← o.stop]; exact o.clock.comp measurable_subtypeVal⟩

end Observation
end
end CoulombR12.Monitor
