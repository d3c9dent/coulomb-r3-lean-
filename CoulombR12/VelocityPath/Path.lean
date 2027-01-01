import CoulombR12.VelocityPath.Move

/-! Choose the last internal pin of a simple connecting path, with the length charged to its own specified edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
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


def Last (a₀ : Specification.Route w H) (x y z : H.verts) (j : Ed a₀.q) (l : ℕ) :=
  j ∈ internal a₀ ∧ j.val = s(z,y) ∧ z ∈ a₀.J.verts ∧
  ∀ R : ℕ → H.verts → Prop, R 0 x →
    (∀ u v, u ∈ a₀.J.verts → v ∈ a₀.J.verts →
      a₀.q.tree.Adj u v → s(u,v) ≠ j.val → ∀ i, R i u → R (i+1) v) →
    ∃ i ≤ l, R i z

theorem select_last (size : (graphOf a₀).edgeSet.ncard ≤ l)
    (a : x ∈ a₀.J.verts) (b : y ∈ a₀.J.verts) (ne : x ≠ y) :
    ∃ (z : H.verts) (j : Ed a₀.q), Last a₀ x y z j l := by
  obtain ⟨W,path⟩ := (a₀.held.connect x a y b).exists_isPath
  let f : ℕ → H.verts := W.getVert
  have start : f 0 = x := W.getVert_zero
  have stop : f W.length = y := W.getVert_length
  have s₁ : InjOn f (Iic W.length) := path.getVert_injOn
  have e (i : ℕ) (h : i < W.length) : a₀.q.tree.Adj (f i) (f (i+1)) :=
    (W.adj_getVert_succ h).1
  have m (i : ℕ) (h : i < W.length) : linkAt f i ∈ a₀.J.edgeSet :=
    (W.adj_getVert_succ h).2
  have inside (i : ℕ) (h : i ≤ W.length) : f i ∈ a₀.J.verts := by
    rcases h.eq_or_lt with rfl|h
    · rwa [stop]
    exact a₀.J.edge_vert (show a₀.J.Adj (f i) (f (i+1)) from m i h)
  have len : W.length ≤ l := by
    have sub : (Finset.range W.length).image (linkAt f) ⊆
        (internal a₀).image Subtype.val := by
      intro u h
      obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp h
      have p := Finset.mem_range.mp k
      exact Finset.mem_image.mpr ⟨⟨linkAt f i,e i p⟩,(Seeds.inside_mem _).mpr (m i p),rfl⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn (no_repeat s₁),Finset.card_range] at card
    exact card.trans (Finset.card_image_le.trans (Seeds.size size))
  have wp : 0 < W.length := Nat.pos_of_ne_zero (fun h =>
    ne (start.symm.trans ((congrArg f h.symm).trans stop)))
  let k := W.length-1
  have kl : k < W.length := by unfold k;omega
  have endeq : f (k+1) = y := by rw [show k+1=W.length by unfold k;omega,stop]
  let j : Ed a₀.q := ⟨linkAt f k,e k kl⟩
  refine ⟨f k,j,(Seeds.inside_mem _).mpr (m k kl),?_,inside k kl.le,?_⟩
  · change s(f k,f (k+1)) = _
    rw [endeq]
  intro R home go
  have follow (i : ℕ) (hi : i ≤ k) : R i (f i) := by
    induction i with
    | zero => rwa [start]
    | succ i ih =>
      have u : i < k := hi
      refine go _ _ (inside i (u.trans kl).le) (inside _ (hi.trans kl.le))
        (e i (u.trans kl)) ?_ i (ih u.le)
      exact fun eq => u.ne (no_repeat s₁ (Finset.mem_range.mpr (u.trans kl))
        (Finset.mem_range.mpr kl) eq)
  exact ⟨k,kl.le.trans len,follow k le_rfl⟩

end
end CoulombR12.VelocityPath
