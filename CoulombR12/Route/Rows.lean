import CoulombR12.Route.Twin
import CoulombR3.Section2.RoughFork

/-! Represent the two outward parts of the actual tree path. The point at index zero is shared, including for a path with one empty part. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}

namespace Frame
variable (d : Frame V a T)

variable {c : Sym2 V} {k l m : ℕ} {H : SimpleGraph V}

abbrev inside (c : Sym2 V) := chordCycleVerts d.G d.tree c
abbrev free (c : Sym2 V) := roughPathPin d.G d.tree d.root c

theorem free_size (c : Sym2 V) (b : chordCycleLen d.G c ≤ 300) :
    Fintype.card (Subtype (d.free c)) ≤ 300 := by
  let f (x : Subtype (d.free c)) : ↥(d.inside c) := ⟨x.val,x.property.1⟩
  have h := Fintype.card_le_of_injective f
    (fun x y g => Subtype.ext (congrArg (fun i : ↥(d.inside c) => i.val) g))
  rw [Fintype.card_coe] at h
  exact h.trans ((chordCycleVerts_card_le d.G d.tree c).trans b)

structure Row (c : Sym2 V) (x y : V) where
  n : ℕ
  atV : ℕ → V
  last : atV n = x
  mem : ∀ i ≤ n, atV i ∈ d.inside c
  down : ∀ i < n, d.edge (atV i) (atV (i+1))
  off : ∀ i < n, ¬ d.under (atV (i+1)) y

theorem extend_row (path : Fin (k+1) → V) (b : path (Fin.last k) = x)
    (m : ∀ i, path i ∈ d.inside c)
    (p : ∀ i : Fin k, d.edge (path i.castSucc) (path i.succ))
    (f : ∀ i : Fin k, ¬ d.under (path i.succ) y) :
    ∃ l : d.Row c x y, l.n = k ∧ l.atV 0 = path 0 := by
  let L (i : ℕ) := path ⟨min i k,Nat.lt_succ_of_le (min_le_right ..)⟩
  have eq (i : ℕ) (h : i ≤ k) : L i = path ⟨i,Nat.lt_succ_of_le h⟩ :=
    congrArg path (Fin.ext (min_eq_left h))
  refine ⟨⟨k,L,(eq k le_rfl).trans b,fun i _ => m _,?_,?_⟩,rfl,eq 0 (Nat.zero_le _)⟩
  · intro i h
    rw [eq i h.le,eq (i+1) h]
    exact p ⟨i,h⟩
  intro i h
  rw [eq (i+1) h]
  exact f ⟨i,h⟩

theorem rows (xy : x ≠ y) (nonedge : ¬ d.G.Adj x y) :
    ∃ l : d.Row s(x,y) x y, ∃ r : d.Row s(x,y) y x,
      2 ≤ l.n+r.n ∧ l.atV 0 = r.atV 0 := by
  obtain ⟨n,path,b₀,b₁,card,join,_,mem,off,depth,par⟩ :=
    rough_fork d.G d.tree d.root x y xy nonedge
  have b (k : Fin 2) (i : Fin (n k)) : d.edge (path k i.castSucc) (path k i.succ) :=
    ⟨depth k i,par k i⟩
  obtain ⟨l,e₀,t₀⟩ := d.extend_row (y:=y) (path 0) b₀ (mem 0) (b 0)
    (fun i => by rw [←b₁]; exact off 0 i)
  obtain ⟨r,e₁,t₁⟩ := d.extend_row (y:=x) (path 1) b₁ (mem 1) (b 1)
    (fun i => by rw [←b₀]; exact off 1 i)
  rw [Fintype.card_sigma,Fin.sum_univ_two,Fintype.card_fin,Fintype.card_fin] at card
  exact ⟨l,r,by rwa [e₀,e₁],t₀.trans (join.trans t₁.symm)⟩

end Frame

end
end CoulombR12.Route
