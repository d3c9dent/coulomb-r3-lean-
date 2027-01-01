import CoulombR12.ChosenTimes.Theorem
import CoulombR12.Moments.Path
import CoulombR12.Moments.Removed
import CoulombR12.Outer.Retain

/-! From actual accepted times and the stated interval rule to the pin estimates, including the retained outer quantile. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

/-- The two histories may use different prescribed sets. The interval
rule is stated only for prescribed weak edges of synchronized paths. -/
structure Draw (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (l k b : ℕ) (d M Z : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (J : Pins.Request n) (τ : Pins.Times n) : Prop where
  slot : J.slot = l
  valid : Valid B u r (labels hn hc) H b J
  draw : τ ∈ admitted B u r (labels hn hc) H k b d M Z J hn
  interval : ∀ j ∈ H.edgeSet, j ∈ J.prescribed → governed B u r.p (labels hn hc) H k J j →
    let f := labels hn hc j
    J.target j ⊆ Dates.middle B u f ∨ (J.target j ⊆ Outer.decile B u f ∧ ¬Outer.delete cal u r.p f)

theorem Draw.allowed (x : Draw cal u r l k b d M Z H hn hc J τ)
    (w : Lane cal u r Λ d M l P) (m : e ∈ H.edgeSet)
    (off : ¬block B u r l (labels hn hc e)) :
    Allowed B u r l d M (labels hn hc e) (τ e) :=
  w.by_choice x.slot x.valid x.draw m (by rw [x.slot]; exact off)

def interior (H : Full n) (L : Finset (Sym2 H.verts)) (i : Sym2 H.verts) :=
  {e : Sym2 (Fin n) | ∃ t ∈ L, t ≠ i ∧ embedEdge H t = e}

theorem sync (L : Finset (Sym2 H.verts)) (i : Sym2 H.verts) :
    synchronized H (interior H L i) L i := fun j h ne => ⟨j,h,ne,rfl⟩

/-- For the outer interval, the weight used here follows from the weak
deletion threshold on this very cycle. No moment estimate or global
compatibility hypothesis is needed for the prescriptions. -/
theorem Draw.sheet (x : Draw cal u r l k b d M Z H hn hc J τ)
    (w : Lane cal u r Λ d M l P) (ch : Chord B u a H hn hc L i)
    (sy : synchronized H J.sync L i) (low : a ≤ 1/10) (caps : a ≤ u.κ ∧ a ≤ 10*u.a) :
    Sheet B u r l k d M (Outer.constant cal u M) H hn hc (interior H L i) τ := by
  refine ⟨fun j m _ off => x.allowed w m (fun v => off v.1),?_⟩
  rintro j m loop ⟨t,ht,ne,rfl⟩ off weak'
  have g : governed B u r.p (labels hn hc) H k J (embedEdge H t) := ⟨sy _ ht ne,loop,weak'⟩
  by_cases y : embedEdge H t ∈ J.prescribed
  · rcases x.interval _ m y g with mid | ⟨dec,keep⟩
    · exact flexible w (Outer.bound cal u M).1 (mid (target_time x.valid x.draw m y))
    exact Outer.admitted_pin w off low caps (ch.weight ht) keep le_rfl weak'
      (dec (target_time x.valid x.draw m y))
  exact flexible w (Outer.bound cal u M).1 (interquartile x.draw m off g (fun z => (y z).elim))

end
end CoulombR12.PinEstimates
