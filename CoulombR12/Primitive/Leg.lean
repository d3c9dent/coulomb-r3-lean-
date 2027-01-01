import CoulombR12.Primitive.Signed

/-! The rough leg used in Gronwall is the ATG comparison trajectory itself. -/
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

private def replace_field {E D : ℝ → R3 → R3} (e : E = D) (Y : RoughLeg (Icc (-a) T) E g) :
    RoughLeg (Icc (-a) T) D g where
  x := Y.x
  v := Y.v
  continuous_x := Y.continuous_x
  continuous_v := Y.continuous_v
  x_equation := Y.x_equation
  v_equation := by rw [←e]; exact Y.v_equation
  field_integrable := by rw [←e]; exact Y.field_integrable

def leg (eq : b.B = Window.canonical F.toDensity) (p : V → RoughPin) (v : V) :
    RoughLeg (Icc (-a) T) F.base.E (b.g.force v) :=
  replace_field (congrArg RoughSpatialField.value eq)
    (RoughLeg.ofSpatialFlow b.B b.reg.origin (b.g.integrable v) (b.initial p v))

theorem path_leg (eq : b.B = Window.canonical F.toDensity) (p : V → RoughPin) (v : V) (s : ℝ) :
    path (F:=F) (leg eq p v) s = b.run p v s := rfl

theorem anchor_initial (b : Frame V a T) (p : V → RoughPin) :
    b.initial p b.root = b.α b.root := by
  unfold Frame.initial
  rw [RoughRootedForest.vertexPhase_parent]
  simp [Frame.forest,roughArrayForest]

theorem anchor_reset (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) :
    ((Short.based b (Short.toZero U anchor p z)).change (U.forces p)).run
      p b.root (anchor p) = z := by
  let q := (Short.based b (Short.toZero U anchor p z)).change (U.forces p)
  change (q.B.flow q.reg.origin (q.g.integrable q.root)).atPhase (q.initial p q.root) (anchor p) = z
  rw [anchor_initial]
  exact Short.inject U anchor p z

end
end CoulombR12.Primitive
