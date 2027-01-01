import CoulombR12.FullMark.Charge

/-! Conditional savings survive with one or several marked pins held fixed. -/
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

include r₀ pr width hr in
theorem others (sub₀ : S ⊆ marks a₀) (mf : Measurable f)
    (act : ∀ g', MixedPins.equal S g g' → f g' ≠ 0 →
      (∃ z, Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g' z) ∧ f g' ≤ Y) :
    lmarginal (laws w cal A v L a₀.F) S f g ≤
      Y * Measured.saving n ^ S.card := by
  obtain ⟨γ,h⟩ := TreeVolume.orient a₀.tree root
  let E := {q | ∃ z, Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p q z}
  have y : MixedPins.Bounds E (marks a₀) (Successive.rank γ root a₀.F)
      (fun _ _ => 1) (laws w cal A v L a₀.F) (fun _ => Measured.saving n) := by
    intro s sub j i rank ref
    apply MixedPins.by_area
    exact marked r₀ pr ⟨hr,h,sub,i,rank⟩ width (p:=p) (o:=o) (β:=β) (E:=E) (fun _ z => z) ref
  have u := MixedPins.fold (z:=Y) (p:=g) y mf sub₀ (by simp only [Finset.prod_const_one,mul_one]; exact act)
  simpa only [Finset.prod_const] using u


end
end CoulombR12.FinalPin
