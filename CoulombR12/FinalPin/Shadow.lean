import CoulombR12.FinalPin.Others

/-! At fixed ordinary pins the same anchor works throughout the two-coordinate projection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FinalPin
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
variable {η : ℝ} (price : FullMark.Prices F w cal A M C₀ v η n J₁)

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (mark : j ∈ marks a₀)
    (live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p g z)

def joint (a₀ : Specification.Route w H) (j : Ed a₀.q)
    (U : Set (PhasePoint × Inner (internal a₀))) (g : Ed a₀.q → RoughPin) :=
  {x : PhasePoint × RoughPin | ∃ g' z, MixedPins.equal (marks a₀) g g' ∧
    z ∈ sectionOf (internal a₀) U x.1 g' ∧ g' j = x.2}

include mark live pr in
theorem reads (g : Ed a₀.q → RoughPin) :
    ∃ s : ℝ, ∀ x ∈ joint a₀ j U g,
      FullMark.Reading F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
        a₀.turn a₀.origin ∅ L j s x := by
  rcases (joint a₀ j U g).eq_empty_or_nonempty with h|⟨x,q,z₂,e₂,u₂,_⟩
  · exact ⟨0,by rw [h]; simp⟩
  have mem := (Finset.mem_filter.mp mark).1
  obtain ⟨Q,hn,hc',g₂,D₂,l₂,_⟩ := live _ _ _ u₂
  refine ⟨anchor a₀.turn a₀.i (times g₂) 0 a₀.F a₀.S j,?_⟩
  rintro y ⟨p,z₁,e₁,u₁,k⟩
  obtain ⟨P,_,hc,g₁,D₁,l₁,b⟩ := live _ _ _ u₁
  refine ⟨P,hn,hc,times g₁,points g₁ z₁,D₁,b,((l₁ j mem).trans k).symm,?_⟩
  intro pair
  have mv : Interior.Moved a₀ (times g₁) (times g₂) := by
    intro i m ne
    by_contra n
    have no : i ∉ marks a₀ := fun h => n (Finset.mem_filter.mp h).2
    exact ne (congrArg Prod.fst ((l₁ i m).trans ((e₁ i no).trans
      ((e₂ i no).symm.trans (l₂ i m).symm))))
  have adj : s(a₀.turn.child j,a₀.turn.father j) ∈ a₀.q.order.R.edgeSet := by
    rw [←a₀.turn.names]; exact pair
  exact Interior.block D₁.real D₂.real pr mv (ends a₀.turn mem).1 (ends a₀.turn mem).2 adj

include mark live pr price r₀ in
theorem cost (g : Ed a₀.q → RoughPin) :
    FullMark.inverse F.base A n (L.speed j) *
      (volume.prod (laws w cal A v L a₀.F j)) (joint a₀ j U g) ≤ power n (FullMark.exponent A v η) := by
  obtain ⟨s,l⟩ := reads pr mark live g
  exact FullMark.encounter_fullmark r₀ price (Finset.mem_filter.mp mark).2 l

end
end CoulombR12.FinalPin
