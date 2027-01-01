import CoulombR12.VelocityVolume.Total

/-! The local velocity volume bound on the original internal pin variables. -/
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


variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {s : Set X} {g₀ : X → Inner (internal a₀)} {orig : X → PhasePoint}

include r₀ pr width hx hy small off in
theorem project (ne : x ≠ y) (rp : 0 < r) (edges : (graphOf a₀).edgeSet.ncard ≤ l)
    (ms : MeasurableSet s) (mf : Measurable g₀) (mo : Measurable orig)
    (h : ∀ ξ ∈ s, ∀ g z, g₀ ξ = read (internal a₀) (g,z) →
      ∀ p ∈ closedBall (orig ξ) (boxScaleP0 n v),
        Shape F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x y r p g z) :
    ∃ t, MeasurableSet t ∧ g₀ '' s ⊆ t ∧
      innerLaw (laws w cal A v L a₀.F) (internal a₀) t ≤
        power n (overhead A v) * (bill F w A l n r * area F w) * ENNReal.ofReal (Volume.ceiling w F.base A) ^ l := by
  have : StandardBorelSpace (Inner (internal a₀)) := standardInner
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let K : Set (X × PhasePoint) := {u | dist u.2 (orig u.1) ≤ boxScaleP0 n v}
  have mk : MeasurableSet K := measurableSet_le
    (measurable_snd.dist (mo.comp measurable_fst)) measurable_const
  have np := zero_lt_one.trans_le r₀.limit.n₁
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw (laws w cal A v L a₀.F) (internal a₀)) volume ms mf mk
      (b := Interior.size (boxScaleP0 n v)) (fun ξ _ => (size_center (orig ξ) _).symm.le)
  have live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Shape F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x y r p g z := by
    intro p g z hz
    obtain ⟨ξ,hξ,e,k⟩ := real p _ hz
    exact h ξ hξ g z e p k
  refine ⟨t,ht.meas,ht.sub,?_⟩
  apply (ENNReal.mul_le_mul_iff_right
    (measure_closedBall_pos volume (0:PhasePoint) (boxScaleP0_pos (d:=v) np)).ne'
    measure_closedBall_lt_top.ne).mp
  obtain ⟨z,j,last⟩ := VelocityPath.select_last edges hx hy ne
  refine lower.trans ((total r₀ pr width hx hy last small off mU rp live edges).trans_eq ?_)
  rw [normalize np]
  unfold Interior.size
  ring


end
end CoulombR12.VelocityVolume
