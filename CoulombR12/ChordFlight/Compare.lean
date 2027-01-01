import CoulombR12.ChordFlight.Transport
import CoulombR12.ChordFlight.Incident

/-! Uniform stopped path agreement whenever the pins on an ancestral route have been fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}

open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}

def Linked (h : Anchor.Mount a₀) (P Q : GroupSystem n) (C χ : ℝ)
    (g g' : Ed a₀.q → RoughPin) :=
  (∀ i, ¬h.free i → Near P Q (code a₀ i) (C * boxScaleP0 n χ)) ∧
  ∀ i, h.free i → g (h.idx i).val = g' (h.idx i).val →
    ∃ t ∈ common P Q, distE P Q (code a₀ (h.pred i)) (code a₀ i) t ≤ 8 * boxScaleP0 n χ

def FreeAt (F : FlowData a σ) (w : Coordinates.Range) (h : Anchor.Mount a₀)
    (χ : ℝ) (P : GroupSystem n) :=
  P.t₁ ≤ σ ∧ ∀ u, h.free u → Smooth F w P (code a₀ u) (boxScaleP0 n χ)

def Same (h : Anchor.Mount a₀) (U : Set a₀.J.verts) (g g' : Ed a₀.q → RoughPin) :=
  ∀ i, h.free i → i ∉ U → g (h.idx i).val = g' (h.idx i).val

variable {g g' : Ed a₀.q → RoughPin}

theorem compare (f : FreeAt F w h χ P) (f' : FreeAt F w h χ Q)
    (p : Linked h P Q C χ g g') (q : Quiet h U x₀) (e : Same h U g g') {m : ℕ}
    (bound : (internal a₀).card ≤ m) :
    Near P Q (code a₀ x₀) (fee F w C m * boxScaleP0 n χ) := by
  have a : 0 ≤ boxScaleP0 n χ := by unfold boxScaleP0; positivity
  have go := q (fun i => Near P Q (code a₀ i) (fee F w C (depth h i) * boxScaleP0 n χ))
  refine Near.mono (go ?_ ?_) (mul_le_mul_of_nonneg_right
    (fee_mono F w C ((short h x₀).trans bound)) a)
  · intro i v
    exact (p.1 i v).mono (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (fee_mono F w C (Nat.zero_le (depth h i)))) a)
  intro i v o z
  obtain ⟨t,ht,k⟩ := p.2 i v (e i v o)
  have u : depth h (h.pred i)+1 = depth h i := h.below _ v.1
  rw [←u,fee]
  exact relay f.1 (f.2 i v) (f'.2 i v) z ht k (fee_nn ..) a

end
end CoulombR12.ChordFlight
