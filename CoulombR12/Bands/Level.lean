import CoulombR3.Section2.PackLemma

/-! Unique outward chains on a degree-two annulus in a finite tree. -/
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

def next (h : T.IsTree) (z v : V) : V :=
  if a : 0 < T.dist z v then
    if d : T.degree v = 2 then treeChild T h z v a d else v
  else v

structure Band (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) : Prop where
  tree : T.IsTree
  pos : 0 < b
  degree : ∀ v, b ≤ T.dist z v → T.dist z v ≤ b + 4 → T.degree v = 2

namespace Band
variable (H : Band T z b)

def point (H : Band T z b) (x : V) (k : ℕ) := (next H.tree z)^[k] x

lemma successor (x : V) (k : ℕ) : H.point x (k+1) = next H.tree z (H.point x k) :=
  Function.iterate_succ_apply' ..

lemma step (lo : b ≤ T.dist z x) (hi : T.dist z x ≤ b+4) :
    T.Adj x (next H.tree z x) ∧ T.dist z (next H.tree z x) = T.dist z x + 1 := by
  have a := H.pos.trans_le lo
  have d := H.degree x lo hi
  rw [next,dite_eq_left a,dite_eq_left d]
  exact treeChild_adj T H.tree z x a d

lemma follows (lo : b ≤ T.dist z x) (hi : T.dist z x ≤ b+4) (a : T.Adj x y)
    (d : T.dist z y = T.dist z x+1) : y = next H.tree z x := by
  have p := H.pos.trans_le lo
  have g := H.degree x lo hi
  have m : y ∈ treeChildren T z x := Finset.mem_filter.mpr ⟨by simpa only [mem_neighborFinset] using a,d⟩
  rw [treeChild_spec T H.tree z x p g,Finset.mem_singleton] at m
  rw [next,dite_eq_left p,dite_eq_left g]
  exact m

lemma level (x₀ : T.dist z x = b) (hk : k ≤ 4) :
    T.dist z (H.point x k) = b + k := by
  induction k with
  | zero => exact x₀
  | succ k ih =>
    have l := ih (by omega)
    rw [H.successor,(H.step (by omega : b ≤ T.dist z (H.point x k)) (by omega)).2,l]
    omega

lemma edge (x₀ : T.dist z x = b) (hk : k < 4) : T.Adj (H.point x k) (H.point x (k+1)) := by
  have l := H.level x₀ hk.le
  rw [H.successor]
  exact (H.step (by omega) (by omega)).1

lemma unique (x₀ : T.dist z x = b) (y₀ : T.dist z y = b) (hk : k ≤ 4)
    (a : H.point x k = H.point y k) : x = y := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have l := H.level x₀ hk
    have u := H.level x₀ (by omega : k ≤ 4)
    have v := H.level y₀ (by omega : k ≤ 4)
    apply ih (by omega)
    apply (exists_unique_treeParent T H.tree z (H.point x (k+1)) (by omega)).unique
    · exact ⟨(H.edge x₀ (by omega : k < 4)).symm,by omega⟩
    refine ⟨?_,by omega⟩
    rw [a]
    exact (H.edge y₀ (by omega : k < 4)).symm

lemma covers (hk : k ≤ 4) (a : T.dist z y = b + k) :
    ∃ x, T.dist z x = b ∧ H.point x k = y := by
  induction k generalizing y with
  | zero => exact ⟨y,a,rfl⟩
  | succ k ih =>
    obtain ⟨v,⟨q,d⟩,_⟩ := exists_unique_treeParent T H.tree z y (by omega)
    obtain ⟨x,f,g⟩ := ih (by omega) (y:=v) (by omega)
    refine ⟨x,f,?_⟩
    rw [H.successor,g]
    exact (H.follows (by omega) (by omega) q.symm d.symm).symm

end Band

end
end CoulombR12.Bands
