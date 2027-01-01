import CoulombR12.Measured.Data

/-! The actual block measurement is exact at the same anchor for all completions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

def anchor (α : Orientation q₀) (i : ℕ) (v₁ : Times q₀) (t₀ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts)) (j : Ed q₀) :=
  (scene q₀ i v₁ t₀ U Y₀).L.anchor (α.child j)

variable (pair : paired q₀ j₁)

namespace Data
include a₁

lemma anchor_in (j : Ed q₀) : anchor α i v₁ t₀ U Y₀ j ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,a₁.real.fits _⟩

include pair

lemma measured :
    y₁.1 j₁ = point (H:=H) P (α.child j₁) (α.father j₁) (anchor α i v₁ t₀ U Y₀ j₁) := by
  rw [a₁.rel.kept j₁ (a₁.real.kept j₁ pair),datum]
  by_cases g : j₁ ∈ use
  · rw [ite_eq_right (not_and.mpr (fun _ h => h g)),truth,anchor,a₁.fit j₁ g pair,
      a₁.real.atom j₁ pair,Restoration.segment,cast_zero _ le_rfl]
    rfl
  unfold paired at pair
  rw [ite_eq_left (And.intro pair g)]
  rfl

include a₂ in
lemma stable (pr : Proper q₀.order) (move : Moved q₀ U v₁ v₂) :
    anchor α i v₁ t₀ U Y₀ j₁ = anchor α i v₂ t₀ U Y₀ j₁ := by
  have a : s(α.child j₁,α.father j₁) ∈ q₀.order.R.edgeSet := by
    rw [← α.names j₁]; exact pair
  exact (Successive.stable_anchors a₁.real a₂.real pr move).2 _ _ a

end Data

end
end CoulombR12.Measured
