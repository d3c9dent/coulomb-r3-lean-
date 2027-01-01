import CoulombR12.Primitive.Geometry
import CoulombR12.Primitive.Leg

/-! At the chosen anchor the root error vanishes. Each transfer is taken at the clipped time of the child measurement. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
open PinMoment
variable {Y₀ : ℝ} {k : ℕ} (eq : b.B = Window.canonical F.toDensity)

structure Play (l : Level) (B : GroupSystem n) (F : FlowData a T) (u₀ : Graph.Settings)
    (b : Frame V a T) (σ : V → Fin n) (p : V → RoughPin) (C D t : ℝ) : Prop where
  field : b.B = Window.canonical F.toDensity
  valid : Valid b B σ p D
  signal : ∀ v, Signal l B a T C u₀ (σ v) (b.g.force v)
  time : t ∈ Icc (-a) B.t₁
  root : b.run p b.root t = phase B (σ b.root) t

variable (w : Play l B F u₀ b σ p C D t)

def err (w : Play l B F u₀ b σ p C D t) (v : V) (r : ℝ) :=
  delta (F:=F) B (σ v) (leg w.field p v) r

include h in
lemma Play.zero : err w b.root (pin t) = 0 := by
  apply start (leg w.field p b.root) (w.signal _)
    (show t ∈ Icc (-a) T from ⟨w.time.1,w.time.2.trans h.orbit.2.1⟩)
  exact w.root

include h in
lemma Play.transfer (e : b.edge v y) :
    pin (p y).1 ∈ Icc 0 B.t₁ ∧
    err w y (pin (p y).1) ≤ err w v (pin (p y).1) + 4*D := by
  obtain ⟨m,q⟩ := w.valid _ _ e
  have s : (p y).1 ∈ Icc (-a) T := ⟨m.1,m.2.trans h.orbit.2.1⟩
  refine ⟨⟨le_max_right ..,max_le m.2 h.pos.le⟩,?_⟩
  apply along (leg w.field p v) (w.signal v) (leg w.field p y) (w.signal y) s
  rw [path_leg,path_leg,flight e s]
  exact q

end
end CoulombR12.Primitive
