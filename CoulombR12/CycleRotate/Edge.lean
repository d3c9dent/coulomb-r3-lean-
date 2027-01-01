import CoulombR12.CycleRotate.Map

/-! Equal pins along the tree path force identical initial phases on its vertices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRotate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Returns CycleMotion CycleLocal
open Spread (Loop skim skim_m roundTrip Layout stem ringOf line)
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
    {a T C δ b d s : ℝ} {u v i j r : V} {l : 2 ≤ D.dist u v}
    {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint}
    {h : Layout D I} {x y : I → RoughPin} {p q : PhasePoint} {z : Config I}

open SimpleGraph

omit [Fintype I] in
lemma chosen (h : Layout D I) (e : D.Adj i j) : ∃ k, h.edge k = s(i,j) := by
  obtain ⟨k,g⟩ := (h.index.trans (Spread.lane h.tree h.root h.root)).surjective
    (⟨s(i,j),e⟩ : D.edgeSet)
  exact ⟨k,congrArg Subtype.val g⟩

variable {X Y : Config I} {k : I}

lemma agrees (same : X.1 k = Y.1 k) :
    (init h F H r X (h.index k) = init h F H r Y (h.index k) ↔
      init h F H r X (stem h.tree h.root h.root (h.index k)) =
        init h F H r Y (stem h.tree h.root h.root (h.index k))) := by
  have e := pin (h:=h) (F:=F) (H:=H) (r:=r) (z:=X) k
  have f := pin (h:=h) (F:=F) (H:=H) (r:=r) (z:=Y) k
  rw [same] at e
  constructor
  · intro b
    rw [b] at e
    exact (forward F _ _).2.1 (sub_right_inj.mp (e.trans f.symm))
  intro b
  rw [b] at e
  exact (forward F _ _).2.1 (sub_left_inj.mp (e.trans f.symm))

lemma across (slot : h.edge k = s(i,j)) (same : X.1 k = Y.1 k) :
    init h F H r X i = init h F H r Y i ↔ init h F H r X j = init h F H r Y j := by
  change s((h.index k).val,stem h.tree h.root h.root (h.index k)) = s(i,j) at slot
  rcases Sym2.eq_iff.mp slot with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact agrees same
  exact (agrees same).symm

omit [Fintype V] [DecidableEq V] in
lemma along (p : D.Walk u v) (A : V → Prop)
    (s : ∀ i j, D.Adj i j → s(i,j) ∈ p.edges → (A i ↔ A j)) :
    ∀ y ∈ p.support, A u ↔ A y := by
  induction p with
  | nil => simp
  | @cons i j k e q ih =>
    rw [Walk.edges_cons] at s
    intro y m
    rw [Walk.support_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact (s i j e List.mem_cons_self).trans
      (ih (fun i j e m => s i j e (List.mem_cons_of_mem _ m)) y m)

def Same (h : Layout D I) (u v : V) (X Y : Config I) :=
  ∀ k, h.edge k ∈ ringOf h.tree s(u,v) → X.1 k = Y.1 k

lemma fixed (m : r ∈ CycleTrim.path h u v) (a : Same h u v X Y) (b : X.2 = Y.2)
    (t : i ∈ CycleTrim.path h u v) : init h F H r X i = init h F H r Y i := by
  have d := along (treePath D h.tree u v) (fun i => init h F H r X i = init h F H r Y i)
    (fun i j e m => by
      obtain ⟨k,g⟩ := chosen h e
      apply across g (a k ?_)
      rw [g,Spread.ring_mk]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr m))
  exact (d i (List.mem_toFinset.mp t)).mp ((d r (List.mem_toFinset.mp m)).mpr
    (by rw [root,root,b]))

end
end CoulombR12.CycleRotate
