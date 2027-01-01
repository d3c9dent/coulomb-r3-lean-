import CoulombR12.Interior.Anchor

/-! On the common prefix, fixed internal readings give exact forest edges and controlled restored bridges. -/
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

variable (r₁ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
    v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
      v₂ 0 a₀.F a₀.S Q)
    (pr : Proper a₀.q.order)
variable (mv : Moved a₀ v₁ v₂)
variable (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
open Successive (atEdge datum_eq clock_range uncast reorient reading)

include r₁ r₂ pr mv in
lemma same_clock (j : Ed a₀.q) (mem : j ∈ Seeds.internal a₀) (ht : v₁ j = v₂ j) :
    atEdge a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j =
      atEdge a₀.turn ∅ v₂ (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) j := by
  unfold atEdge
  split
  next h =>
    have k : j.val ∈ a₀.q.order.R.edgeSet := h.1
    rw [a₀.turn.names] at k
    exact block r₁ r₂ pr mv (ends a₀.turn mem).1 (ends a₀.turn mem).2 k
  exact ht

include r₁ r₂ pr mv a₁ a₂ in
lemma distance (j : Ed a₀.q) (mem : j ∈ Seeds.internal a₀) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let s := atEdge a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j
    let u := ‖Restoration.segment P (a₀.turn.child j) (a₀.turn.father j) s - Restoration.segment Q (a₀.turn.child j) (a₀.turn.father j) s‖
    u ≤ 2*boxScaleP0 n v ∧ (j.val ∈ a₀.q.order.forest.edgeSet → u = 0) := by
  intro s u
  have p := boxScaleP0_pos (d:=v) (show 0 < (n:ℝ) by
    obtain ⟨_,hn,_⟩ := r₁.pay
    exact_mod_cast (show 0 < n by omega))
  by_cases f : j.val ∈ a₀.q.order.forest.edgeSet
  · have d := ((a₁.kept j f).symm.trans eq).trans (a₂.kept j f)
    rw [datum_eq,datum_eq,←same_clock r₁ r₂ pr mv j mem ht] at d
    have z : u = 0 := norm_sub_eq_zero_iff.mpr d
    exact ⟨z.trans_le (by positivity),fun _ => z⟩
  have k : ¬paired a₀.q j := fun a => f (r₁.kept j a)
  have b := cell_near p (((a₁.free j f).symm.trans (congrArg (TreeVolume.cell _) eq)).trans (a₂.free j f))
  rw [truth,truth,←ht] at b
  refine ⟨?_,fun e => (f e).elim⟩
  unfold u s atEdge
  rw [ite_eq_right (fun e => k e.1)]
  exact b

include r₁ r₂ pr mv a₁ a₂ in
lemma fixed (bar : A.Tbar ≤ 1) (fit : Fits a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S))
    (j : Ed a₀.q) (mem : j ∈ Seeds.internal a₀) (name : j.val = s(x,y)) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
    let s := activeTime c x y
    s ∈ common P Q ∧ distE P Q x y s ≤ 8*boxScaleP0 n v ∧
    (c.forest.Adj x y → dy P Q x y s = 0 ∧ dw P Q x y s = 0) := by
  intro c s
  have u := clock_range r₁ bar a₀.turn ∅ j
  have u' := clock_range r₂ bar a₀.turn ∅ j
  rw [←same_clock r₁ r₂ pr mv j mem ht] at u'
  unfold s
  rw [←reading r₁ fit j name]
  have a := uncast (P:=P) (Q:=Q) (i:=x.val) (j:=y.val) u.1
  rw [reorient (x:=x) (y:=y) a₀.turn j name] at a
  obtain ⟨r,b⟩ := distance r₁ r₂ pr mv a₁ a₂ j mem ht eq
  have pos : 0 ≤ duration P Q := le_min r₁.physical_copy.nn r₂.physical_copy.nn
  refine ⟨⟨le_max_right ..,max_le (le_min u.2 u'.2) pos⟩,?_,?_⟩
  · exact a.trans ((mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))
  intro e
  have f : j.val ∈ a₀.q.order.forest.edgeSet := by rw [name]; exact e
  rw [b f,mul_zero,distE] at a
  exact ⟨norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans a),
    norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans a)⟩

end
end CoulombR12.Interior
