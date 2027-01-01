import CoulombR12.ChordFlight.Place

/-! Independence from a given set of variable tree pins, stated as induction on predecessors. -/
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

def Quiet (h : Anchor.Mount a₀) (U : Set a₀.J.verts) (v : a₀.J.verts) :=
  ∀ g : a₀.J.verts → Prop, (∀ i, ¬h.free i → g i) →
    (∀ i, h.free i → i ∉ U → g (h.pred i) → g i) → g v

lemma ends (f : ¬h.free x₀) : Quiet h U x₀ := fun _ z _ => z x₀ f

lemma previous (f : h.free x₀) (e : x₀ ∉ U) (m : Quiet h U (h.pred x₀)) :
    Quiet h U x₀ := fun g z b => b x₀ f e (m g z b)

lemma Quiet.mono {V : Set a₀.J.verts} (v : Quiet h U x₀) (m : V ⊆ U) :
    Quiet h V x₀ :=
  fun g z b => v g z fun i f e => b i f (fun q => e (m q))

def depth (h : Anchor.Mount a₀) (x₀ : a₀.J.verts) := (twig a₀.q a₀.J).dist h.left x₀

lemma down (f : h.free x₀) : depth h (h.pred x₀) < depth h x₀ :=
  (h.below _ f.1).le

lemma low (m : ∀ i ∈ U, depth h x₀ ≤ depth h i) (o : x₀ ∉ U) : Quiet h U x₀ := by
  induction x₀ using WellFounded.induction (measure (depth h)).wf with
  | h x ih =>
    by_cases f : h.free x
    · have g := down f
      exact previous f o (ih _ g (fun i v => g.le.trans (m i v))
        (fun v => g.not_ge (m _ v)))
    exact ends f

lemma self_pred (f : h.free x₀) : Quiet h {x₀} (h.pred x₀) := by
  apply low
  · rintro _ rfl
    exact (down f).le
  exact fun e => (down f).ne (congrArg (depth h) (mem_singleton_iff.mp e))

end
end CoulombR12.ChordFlight
