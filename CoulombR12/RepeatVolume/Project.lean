import CoulombR12.RepeatVolume.Total

/-! The projected repeated-hit set has a measurable cover with the required pin saving. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatVolume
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
    (off : marks a₀ = ∅)
open RepeatPins (Trace Place endPin)
open VelocityVolume (area plain)
open RepeatMeasure (price)
open Returns (Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {u : H.verts} {j₀ : Ed a₀.q}
    {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (site : Place a₀ x y u z j₀ j l)
    (cp : 0 ≤ C) (sc : RepeatHit.Size F w l n)

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {s : Set X} {g₀ : X → Inner (internal a₀)} {orig : X → PhasePoint}

include r₀ pr width off site cp sc in
theorem project (len : a = A.Tbar) (edges : (graphOf a₀).edgeSet.ncard ≤ l)
    (ms : MeasurableSet s) (mf : Measurable g₀) (mo : Measurable orig)
    (h : ∀ ξ ∈ s, ∀ g z₁, g₀ ξ = read (internal a₀) (g,z₁) →
      ∀ p ∈ closedBall (orig ξ) (boxScaleP0 n v),
        Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x p g z₁ ∧
        ∃ P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p g P) :
    ∃ t, MeasurableSet t ∧ g₀ '' s ⊆ t ∧
      innerLaw (laws w cal A v L a₀.F) (internal a₀) t ≤
        power n (overhead A v) * (price F w A C n * area F w) * ENNReal.ofReal (Volume.ceiling w F.base A) ^ l := by
  have : StandardBorelSpace (Inner (internal a₀)) := standardInner
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let K : Set (X × PhasePoint) := {u | dist u.2 (orig u.1) ≤ boxScaleP0 n v}
  have mk : MeasurableSet K := measurableSet_le
    (measurable_snd.dist (mo.comp measurable_fst)) measurable_const
  have np := zero_lt_one.trans_le r₀.limit.n₁
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw (laws w cal A v L a₀.F) (internal a₀)) volume ms mf mk
      (b := Interior.size (boxScaleP0 n v)) (fun ξ _ => (size_center (orig ξ) _).symm.le)
  have live : ∀ p g z₁, z₁ ∈ sectionOf (internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x p g z₁ ∧
        ∃ P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p g P := by
    intro p g z hz
    obtain ⟨ξ,hξ,e,k⟩ := real p _ hz
    exact h ξ hξ g z e p k
  refine ⟨t,ht.meas,ht.sub,?_⟩
  apply (ENNReal.mul_le_mul_iff_right
    (measure_closedBall_pos volume (0:PhasePoint) (boxScaleP0_pos (d:=v) np)).ne'
    measure_closedBall_lt_top.ne).mp
  refine lower.trans ((total r₀ pr width off site cp sc mU len live edges).trans_eq ?_)
  rw [normalize np]
  unfold Interior.size
  ring


end
end CoulombR12.RepeatVolume
