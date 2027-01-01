import CoulombR12.VelocityVolume.Ball
import CoulombR12.VelocityVolume.Shape

/-! Integrate one ordinary pin in the original product law, retaining the measured root volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts) (last : Last a₀ x y z j l)
    (small : boxScaleP0 n v ≤ r) (off : marks a₀ = ∅)


variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (rp : 0 < r)
    (live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Shape F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x y r p g z)

def bill (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (l n : ℕ) (r : ℝ) :=
  charge A.Tbar σ (Volume.constant w F.base A * Real.log n ^ 3) (factor F w l * r)

include r₀ pr width hx hy last small off m rp live


lemma choose_pin (g : Ed a₀.q → RoughPin) (p : PhasePoint) :
    lmarginal (laws w cal A v L a₀.F) {j}
      (fun g => volume (sectionOf (internal a₀) U p g)) g ≤
    Interior.size (Cuts.diameter A n v 1)*bill F w A l n r := by
  let f (u : RoughPin) := volume (sectionOf (internal a₀) U p (update g j u))
  have t : Measurable f := (measurable_slice m p).comp (measurable_update g)
  have price (u : RoughPin) : f u ≤ Interior.size (Cuts.diameter A n v 1) :=
    Interior.fibre r₀ pr width hx (fun z h => actual (live p _ z h))
  rw [lmarginal_singleton]
  change (∫⁻ u, f u ∂(laws w cal A v L a₀.F j)) ≤ _
  by_cases a : ∀ u, f u = 0
  · rw [funext a,lintegral_zero];exact bot_le
  push Not at a
  obtain ⟨u,q⟩ := a
  obtain ⟨z₁,z⟩ := nonempty_of_measure_ne_zero q
  obtain ⟨_,_,_,_,d₁,_⟩ := live p _ z₁ z
  have no := plain off last.1
  rw [Volume.price_eq _ _ _ _ _ _ _ (mt (d₁.real.pair_tag j) no),ite_eq_right no,one_smul]
  refine slice (mul_pos (VelocityPath.factor_pos ..) rp) (Volume.extent_pos w F.base)
    (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi j) t price ?_
  intro u v q q' e
  obtain ⟨z₁,u₁⟩ := nonempty_of_measure_ne_zero q
  obtain ⟨z₂,u₂⟩ := nonempty_of_measure_ne_zero q'
  have g₁ := live p _ z₁ u₁
  have g₂ := live p _ z₂ u₂
  have h := spread r₀ pr hy last small off g₁ g₂ (fun i d => by rw [update_of_ne d,update_of_ne d])
    (by rw [update_self,update_self];exact e)
  rwa [update_self,update_self] at h

end
end CoulombR12.VelocityVolume
