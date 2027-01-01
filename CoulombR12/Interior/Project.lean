import CoulombR12.Interior.Normalize
import CoulombR12.Interior.Total
import CoulombR12.Projection.Average

/-! Project full histories after averaging the initial coordinate. Only the relative reads are retained. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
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

open Measured (Data Ready anchor times points)
variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (step : Opened a₀ γ root S j)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    (width : 2 ≤ C₀) (h₁ : p ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (h₂ : p ∈ closedBall (history Q 0 root) (boxScaleP0 n v))
open scoped CoulombR12.Volume
open Volume (laws)
variable (hr : root ∈ a₀.J.verts) {E : Set PhasePoint} {g : Ed a₀.q → RoughPin}
    {Y : ℝ≥0∞} {f : (Ed a₀.q → RoughPin) → ℝ≥0∞}

open FirstEquality (power power_plus power_le)
open Seeds (internal Inner read)
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {s : Set X} {g₀ : X → Inner (internal a₀)} {orig : X → PhasePoint}
    {R : (Ed a₀.q → RoughPin) → Set PhasePoint} {J₀ : ℕ}

lemma standardInner {ι : Type} [Countable ι] :
    StandardBorelSpace (PhasePoint × (ι → RoughPin)) := by
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  have : StandardBorelSpace RoughPin := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

include r₀ pr width hr in
theorem project (edges : (Seeds.graphOf a₀).edgeSet.ncard ≤ J₀)
    (ms : MeasurableSet s) (mf : Measurable g₀) (mo : Measurable orig)
    (bill : ∀ g, MeasurableSet (R g) ∧ volume (R g) ≤ Y)
    (h : ∀ ξ ∈ s, ∀ g z, g₀ ξ = read (internal a₀) (g,z) →
      ∀ p ∈ closedBall (orig ξ) (boxScaleP0 n v),
        Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g z ∧
        ∀ g', MixedPins.equal (marks a₀) g' g → p ∈ R g') :
    ∃ t, MeasurableSet t ∧ g₀ '' s ⊆ t ∧
      innerLaw (laws w cal A v L a₀.F) (internal a₀) t ≤
        power n (overhead A v) * Y * ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀ := by
  have : StandardBorelSpace (Inner (internal a₀)) := standardInner
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let K : Set (X × PhasePoint) := {u | dist u.2 (orig u.1) ≤ boxScaleP0 n v}
  have mk : MeasurableSet K := measurableSet_le
    (measurable_snd.dist (mo.comp measurable_fst)) measurable_const
  have np := zero_lt_one.trans_le r₀.limit.n₁
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw (laws w cal A v L a₀.F) (internal a₀)) volume ms mf mk
      (b := size (boxScaleP0 n v)) (fun ξ _ => (size_center (orig ξ) _).symm.le)
  have live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g z := by
    intro p g z hz
    obtain ⟨ξ,hξ,e,k⟩ := real p _ hz
    exact (h ξ hξ g z e p k).1
  have l : Limit a₀ U Y := by
    intro g'
    refine ⟨R g',(bill g').1,(bill g').2,?_⟩
    intro p g z he hz
    obtain ⟨ξ,hξ,e,k⟩ := real p _ hz
    exact (h ξ hξ g z e p k).2 g' he
  refine ⟨t,ht.meas,ht.sub,?_⟩
  apply (ENNReal.mul_le_mul_iff_right
    (measure_closedBall_pos volume (0:PhasePoint) (boxScaleP0_pos (d:=v) np)).ne'
    measure_closedBall_lt_top.ne).mp
  refine lower.trans ((total r₀ pr width hr mU live edges l).trans_eq ?_)
  rw [normalize np]
  unfold size
  ring

end
end CoulombR12.Interior
