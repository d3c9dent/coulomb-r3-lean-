import CoulombR12.Interior.Boundary

/-! Interior diameter with a free exterior and a single absolute phase initialization. -/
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
variable (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)}
open Reduction.Blocks (embedEdge)
variable (sub : V ⊆ a₀.J.verts) (seen : Agreed a₀ V v₁ v₂ y₁ y₂)
    (bd : Closed F A a₀ hn hc V) (bd' : Closed F A a₀ hn hc' V)
    (start : Successive.Starts P Q root n v (2*C₀))

/- The whole internal tree has no crossing prescribed deletion. The only
    smaller regions used in this diameter estimate occur during the
    successive exposure of a marked pin. -/
variable (scope : V = a₀.J.verts ∨ ∃ j ∈ Seeds.internal a₀, tagged a₀.F a₀.q j)

include r₀ r₁ r₂ pr mv a₁ a₂ sub seen bd bd' start scope in
theorem keep (route : Restore.Route H V root (sectionTree a₀.q.tree V)) :
    Restore.keeps P Q V (Cuts.diameter A n v 1) := by
  obtain ⟨_,_,_,h,f⟩ := r₁.pay
  obtain ⟨_,_,_,h',g⟩ := r₂.pay
  have u := r₀.regular
  have d₀ := Restore.assemble_on u h h' f g (together r₁ r₂ pr mv sub seen)
  let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
  have eq (x : H.verts) (i : x ∈ V) (y : H.verts) (j : y ∈ V)
      (e : a₀.q.tree.Adj x y) :=
    translate r₁ r₂ pr mv a₁ a₂ r₀ (sub i) (sub j) e (seen x i y j e)
  have side : Restore.Side (h.twin h') F.base A c V (Cuts.exponent A) 0 := by
    refine ⟨le_rfl,fun x i y j m => (eq _ i _ j (a₀.sub m)).2.2 m,
      fun x i y j m => Or.inl ⟨bd x i y j m,bd' x i y j m⟩,?_⟩
    intro x i y j m
    change a₀.q.order.π.middle = some s(x,y) at m
    rw [a₀.middle] at m
    obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp m
    rcases scope with full|⟨l,mem,tag⟩
    · obtain ⟨_,_,_,_,_,pp,_⟩ := r₁
      have g : Ordering.SeedInfo w F.base A β k _ _ a₀.J a₀.cut := pp
      have ee : embedEdge a₀.J e ∈ a₀.J.edgeSet := by
        have h₀ := g.pr e he
        induction e using Sym2.inductionOn with | _ x y => exact h₀
      rw [eq] at ee
      exact (j (full.symm ▸ a₀.J.edge_vert (a₀.J.adj_symm ee))).elim
    have inside : label a₀.q l ∈ (a₀.J.map H.hom).edgeSet := (Finset.mem_filter.mp mem).2
    have ml := FirstEquality.mem_label a₀.span l
    refine Or.inl ⟨?_,?_⟩
    · obtain ⟨_,_,_,sm,_,pp,rr⟩ := r₁
      have g : Ordering.SeedInfo w F.base A β k _ _ a₀.J a₀.cut := pp
      rw [← eq]
      exact ((g.ask e he).2.2 _ inside ((rr.2.dist _ ml).mpr tag)).trans
        (Real.one_le_rpow sm.data.jump.one (Cuts.ep A).le)
    obtain ⟨_,_,_,sm,_,pp,rr⟩ := r₂
    have g : Ordering.SeedInfo w F.base A β k _ _ a₀.J a₀.cut := pp
    rw [← eq]
    exact ((g.ask e he).2.2 _ inside ((rr.2.dist _ ml).mpr tag)).trans
      (Real.one_le_rpow sm.data.jump.one (Cuts.ep A).le)
  have cost := r₀.limit
  have lo : boxScaleP0 n v ≤ Cuts.budget A n v 1 := Cuts.start zero_lt_one le_rfl cost.n₁
  have xp := (boxScaleP0_pos (d:=v) (h.twin h').l.positive).le.trans lo
  have cross : Restoration.Bridges P Q c (sectionTree a₀.q.tree V)
      (8*Cuts.budget A n v 1) := by
    intro i j e n₀
    have q : ¬c.R.Adj i j := fun m => n₀ (d₀.legal.sub m)
    have b := (eq _ e.2.1 _ e.2.2 e.1).2.1
    change distE P Q i j (activeTime c i j) ≤ _ at b
    rw [activeTime,ite_eq_right q] at b
    exact b.trans (mul_le_mul_of_nonneg_left lo (by norm_num))
  obtain ⟨s,hs,near⟩ := start
  have pay := cost.total r₀.lo zero_lt_one le_rfl a₀.i
  have nn : 0 ≤ Cuts.impulse cal A n 1 := by
    unfold Cuts.impulse Restore.allowance Passages.radius
    positivity [cal.pos2]
  have a := d₀.diameter r₀.scales u.data.scale r₀.M₁ r₀.small side route xp
    ((add_le_add le_rfl nn).trans pay) (by norm_num) cross hs
    (near.trans (mul_le_mul_of_nonneg_left lo (mul_nonneg (by norm_num) r₀.width)))
  exact fun i hi t ht => (a i hi t ht).trans (cost.result r₀.lo zero_lt_one)

end
end CoulombR12.Interior
