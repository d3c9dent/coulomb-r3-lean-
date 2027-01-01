import CoulombR12.SingleAnchor.Shift

/-! Geometric facts about the two vertices of the main pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related)
open Volume (paired tagged Realizes)
open Reduction.Blocks (embedEdge)
open FirstEquality (power)
attribute [local instance high] Replay.liveEq
variable {F : FlowData a σ} {cal₀ : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L₁ : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Measured.Ready F w cal₀ A Λ d M ε D Z v 2 k b n J₁)
    (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₂ 0 a₀.F a₀.S Q)
    (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)

lemma two {α : Type*} {x y i j : α}
    (u : i ∈ ({x,y} : Set α)) (v : j ∈ ({x,y} : Set α)) (ne : i ≠ j) : s(i,j) = s(x,y) := by
  simp only [mem_insert_iff,mem_singleton_iff] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (ne rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (ne rfl).elim

lemma inside (name : j.val = s(x,y)) (mem : j ∈ Seeds.internal a₀) :
    ({x,y} : Set H.verts) ⊆ a₀.J.verts := by
  have m := (Chords.inside_mem j).mp mem
  rw [name] at m
  have e : a₀.J.Adj x y := m
  exact Set.insert_subset (a₀.J.edge_vert e)
    (Set.singleton_subset_iff.mpr (a₀.J.edge_vert e.symm))

lemma linked (name : j.val = s(x,y)) :
    Restore.Route H ({x,y} : Set H.verts) x
      (Successive.sectionTree a₀.q.tree {x,y}) := by
  have m : x ∈ ({x,y} : Set H.verts) := by simp
  have e := j.property
  rw [name] at e
  refine ⟨m,fun _ _ e => a₀.span e.1,fun _ _ e => e.2.1,?_⟩
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact SimpleGraph.Reachable.rfl
  exact (show (Successive.sectionTree a₀.q.tree {x,z}).Adj x z from ⟨e,m,by simp⟩).reachable

lemma agreed (name : j.val = s(x,y)) (ht : v₁ j = v₂ j) (hv : y₁.1 j = y₂.1 j) :
    Interior.Agreed a₀ {x,y} v₁ v₂ y₁ y₂ := by
  intro i u l v e
  have h : (⟨s(i,l),e⟩ : Ed a₀.q) = j := Subtype.ext ((two u v e.ne).trans name.symm)
  simp only [h,ht,hv,and_self]

lemma apart_block (name : j.val = s(x,y)) (off : ¬Volume.paired a₀.q j) :
    ∀ i ∈ ({x,y} : Set H.verts), ∀ l ∈ ({x,y} : Set H.verts), ¬a₀.q.order.R.Adj i l := by
  intro i u l v e
  apply off
  rw [Volume.paired,name,←two u v e.ne]
  exact e

end
end CoulombR12.SingleAnchor
