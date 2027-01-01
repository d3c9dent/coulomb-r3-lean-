import CoulombR12.Interior.Reorient

/-! The cover needs equality only of the active paired anchor. -/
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
variable {γ : Orientation a₀.q}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      γ a₀.origin ∅ L v₁ y₁ P hn hc)
    (tag : tagged a₀.F a₀.q j)
    (cmp : Successive.Comparison w F.base A P Q (γ.father j) 8 (2*C₀) v (L.speed j))

include r₀ d₁ tag cmp in
lemma cover (same : paired a₀.q j →
      anchor γ a₀.i v₁ 0 a₀.F a₀.S j = anchor γ a₀.i v₂ 0 a₀.F a₀.S j) :
    (v₁ j,y₁.1 j) ∈ Measured.cover F w cal A M C₀ v J₁ a₀.i γ 0 a₀.F a₀.S L v₂ Q j := by
  simp only [Measured.cover]
  split
  next pair =>
    refine ⟨trivial,?_⟩
    rw [←same pair]
    have sc := Data.scale r₀.toFrame d₁ tag
    have a := Data.echo r₀.toFrame d₁ tag (Data.anchor_in d₁ j) cmp
      (by rw [Data.measured d₁ pair,sub_self,norm_zero]
          exact mul_nonneg (by norm_num) (boxScaleP0_pos (zero_lt_one.trans_le sc.large)).le)
    have u := d₁.real.block_bound r₀.bounds d₁.shell d₁.rel j pair
    apply MarkPins.to_block a (zero_lt_one.trans_le sc.large) sc.pos (Measured.room sc cal M C₀) _
      (Measured.slower sc cal M C₀)
    rw [Prod.norm_def,Measured.size_eq]
    exact (max_le u.1 u.2).trans (le_add_of_nonneg_right (by positivity [sc.pos]))
  next out =>
    unfold Measured.splitLaw
    split
    · have u := Data.velocity r₀.toFrame d₁ tag out
      exact ⟨(Data.time d₁ tag out).1,u⟩
    next g =>
      exact Measured.separate_mem r₀.toFrame d₁ tag out cmp
        (r₀.fit _ (Data.bounds d₁ tag).2 (lt_of_not_ge g))

end
end CoulombR12.Interior
