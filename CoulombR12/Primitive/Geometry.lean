import CoulombR12.Primitive.Signed
import CoulombR12.Primitive.Cross
import CoulombR12.Primitive.Chain

/-! Every geometric root path follows the actual parent relation and crosses each child at its signed pin. -/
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

def route (b : Frame V a T) (y : V) := treePath b.G b.tree b.root y
def clock (b : Frame V a T) (p : V → RoughPin) (y : V) (k : ℕ) :=
  pin (p ((route b y).getVert (k+1))).1

lemma step (m : k < (route b y).length) :
    b.edge ((route b y).getVert k) ((route b y).getVert (k+1)) := by
  let W := route b y
  have e (i : ℕ) := geodesic_getVert_dist (i:=i) b.G b.tree b.root y W (treePath_length ..)
  have h := e (i:=k+1) m
  have dp : 0 < b.G.dist b.root (W.getVert (k+1)) := by rw [h]; omega
  refine ⟨dp,(exists_unique_treeParent b.G b.tree b.root _ dp).unique
    (treeParent_spec b.G b.tree b.root _ dp) ⟨(W.adj_getVert_succ m).symm,?_⟩⟩
  exact (congrArg (·+1) (e (i:=k) m.le)).trans h.symm

lemma flight (e : b.edge v y) (m : (p y).1 ∈ Icc (-a) T) :
    b.run p y (p y).1 - b.run p v (p y).1 = (p y).2 := by
  rw [b.fly (p:=p) (l:=(p y).2.1) (r:=(p y).2.2) e m m rfl,
    (b.B.flow m (b.g.integrable y)).initial m,add_sub_cancel_left]

def Valid (b : Frame V a T) (B : GroupSystem n) (σ : V → Fin n)
    (p : V → RoughPin) (D : ℝ) :=
  ∀ v y, b.edge v y → (p y).1 ∈ Icc (-a) B.t₁ ∧
    ‖(p y).2-Restoration.segment B (σ y) (σ v) (p y).1‖ ≤ D

def Tracks (b : Frame V a T) (p : V → RoughPin) (M R : ℝ) :=
  ∀ y, ((route b y).length:ℝ) ≤ R ∧ pathVar (route b y).length (clock b p y) ≤ M

end
end CoulombR12.Primitive
