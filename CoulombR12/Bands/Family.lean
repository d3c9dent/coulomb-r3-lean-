import CoulombR12.Bands.Level

/-! The induced annulus is a disjoint union of length-four paths, with exact adjacency and range. -/
open Set Function
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Bands
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {z x y : V} {b k l : ℕ}
set_option maxHeartbeats 850000

abbrev Row (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) :=
  {w : V // w ∈ treeLevel T z b} × Fin 5

def Strips (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) : Prop :=
  ∃ g : Row T z b → V, Injective g ∧
    (∀ r, g (r,0) = r.val) ∧
    (∀ a, T.dist z (g a) = b + a.2.val ∧ T.degree (g a) = 2) ∧
    Set.range g = {v | b ≤ T.dist z v ∧ T.dist z v ≤ b+4} ∧
    ∀ a d, T.Adj (g a) (g d) ↔
      a.1 = d.1 ∧ (a.2.val + 1 = d.2.val ∨ d.2.val + 1 = a.2.val)

namespace Band
variable (H : Band T z b)

lemma forward (x₀ : T.dist z x = b) (y₀ : T.dist z y = b) (hk : k ≤ 4) (hl : l ≤ 4)
    (h : k+1 = l) :
    T.Adj (H.point x k) (H.point y l) ↔ x = y := by
  subst l
  constructor
  · intro q
    have hx := H.level x₀ hk
    have hy := H.level y₀ hl
    have r := H.follows (x:=H.point x k) (y:=H.point y (k+1))
      (by omega) (by omega) q (by omega)
    rw [← H.successor] at r
    exact H.unique x₀ y₀ hl r.symm
  · rintro rfl
    exact H.edge x₀ (by omega)

include H in
theorem strips : Strips T z b := by
  let g : Row T z b → V := fun a => H.point a.1.val a.2.val
  have h (a : Row T z b) : T.dist z a.1.val = b := (Finset.mem_filter.mp a.1.property).2
  have c (a : Row T z b) : a.2.val ≤ 4 := by omega
  have d (a : Row T z b) : T.dist z (g a) = b+a.2.val := H.level (h a) (c a)
  refine ⟨g,?_,fun _ => rfl,?_,?_,?_⟩
  · intro a q e
    have r := d a
    rw [e,d] at r
    have eq : a.2 = q.2 := Fin.ext (by omega)
    change H.point a.1.val a.2.val = H.point q.1.val q.2.val at e
    rw [eq] at e
    exact Prod.ext (Subtype.ext (H.unique (h a) (h q) (c q) e)) eq
  · intro a
    have l := d a
    refine ⟨l,H.degree _ (by omega) (by omega)⟩
  · ext v
    constructor
    · rintro ⟨a,rfl⟩
      have l := d a
      exact ⟨by omega,by omega⟩
    rintro ⟨x,y⟩
    obtain ⟨w,hw,e⟩ := H.covers (k:=T.dist z v-b) (by omega) (y:=v) (by omega)
    exact ⟨(⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩,⟨T.dist z v-b,by omega⟩),e⟩
  · intro a q
    constructor
    · intro e
      have p := H.tree.dist_eq_dist_add_one_of_adj z e
      rw [d,d] at p
      rcases p with p|p
      · have i : q.2.val+1 = a.2.val := by omega
        have eq := (H.forward (h q) (h a) (c q) (c a) i).mp e.symm
        exact ⟨Subtype.ext eq.symm,Or.inr i⟩
      · have i : a.2.val+1 = q.2.val := by omega
        have eq := (H.forward (h a) (h q) (c a) (c q) i).mp e
        exact ⟨Subtype.ext eq,Or.inl i⟩
    rintro ⟨u,v|v⟩
    · exact (H.forward (h a) (h q) (c a) (c q) v).mpr (congrArg Subtype.val u)
    exact ((H.forward (h q) (h a) (c q) (c a) v).mpr (congrArg Subtype.val u.symm)).symm

end Band

end
end CoulombR12.Bands
