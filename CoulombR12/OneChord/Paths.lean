import CoulombR12.OneChord.Cut

/-! Serial, fork and triangle choices of ordinary pins on the fundamental path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneChord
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
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v C k b n J₁)
    (len : a = A.Tbar) (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open SimpleGraph
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)


lemma line (v : ChordFlight.Line h x₀ y₀) :
    Separates h x₀ y₀ x₀ ∧ Separates h x₀ y₀ (h.pred x₀) := by
  obtain ⟨f,z,q,_⟩ := v
  refine ⟨separate f (q.mono (by simp)),fun m => separate z (q.mono (by simp)) ?_⟩
  have b := spoke_adj f
  refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨b.symm,?_⟩)) m
  intro g
  have d := mem_singleton_iff.mp g
  rw [Sym2.eq_swap,spoke f,spoke z] at d
  exact distinct f z b.ne (congrArg Subtype.val (h.edge_injective d))

lemma split (v : ChordFlight.Split h x₀ y₀) (e : loose a₀ (x₀,y₀)) :
    Separates h x₀ y₀ x₀ ∧ Separates h x₀ y₀ y₀ := by
  obtain ⟨f,z,q,r⟩ := v
  have ne : x₀ ≠ y₀ := e.1.ne
  exact ⟨separate f (ChordFlight.previous z ne.symm (r.mono (by simp))),
    flip (separate z (ChordFlight.previous f ne (q.mono (by simp))))⟩

lemma angle (v : ChordFlight.Angle h x₀ y₀) :
    Separates h x₀ y₀ x₀ :=
  separate v.1 (ChordFlight.ends v.2.1)

end
end CoulombR12.OneChord
