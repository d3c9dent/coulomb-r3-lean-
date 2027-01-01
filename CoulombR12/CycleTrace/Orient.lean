import CoulombR3.Section3.LagCircuit

/-! Orient the two paths left after opening a circuit at two transitions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag TreeVolume
set_option linter.unusedSectionVars false
variable {V X : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {s : Finset V} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

variable (c : Circuit V) (i j : V)

def rank (x : V) := (c.reach i x).choose
lemma bound (x : V) : rank c i x < Fintype.card V := (c.reach i x).choose_spec.1
lemma atRank (x : V) : c.pred^[rank c i x] i = x := (c.reach i x).choose_spec.2

@[simp] lemma rankAt {n : ℕ} (h : n < Fintype.card V) :
    rank c i (c.pred^[n] i) = n :=
  congrArg Fin.val ((c.index i).1 (a₁:=⟨_,bound c i _⟩) (a₂:=⟨n,h⟩) (atRank c i _))

@[simp] lemma root : rank c i i = 0 :=
  rankAt c i (n:=0) (by have := c.size; omega)

lemma up {x : V} (h : x ≠ c.after i) :
    rank c i (c.pred x) = rank c i x + 1 := by
  have hh : rank c i x + 1 < Fintype.card V :=
    lt_of_le_of_ne (bound c i x) fun e => h ((atRank c i x).symm.trans (c.last i e))
  simpa only [iterate_succ_apply',atRank] using rankAt c i hh

lemma down {x : V} (h : x ≠ i) : rank c i x = rank c i (c.after x) + 1 := by
  simpa only [Circuit.before_after] using up c i (x:=c.after x)
    (fun e => h (c.pred.symm.injective e))

abbrev left (x : V) := rank c i x < rank c i j


def parent (x : V) := if left c i j x then c.after x else c.pred x
def link (x : V) := if left c i j x then x else c.pred x
def child (x : V) := if left c i j x then x else c.after x
def height (x : V) :=
  if left c i j x then rank c i x else Fintype.card V - rank c i x

def rest := (Finset.univ.erase i).erase j

lemma drops (x : V) (hx : x ∈ c.trail i) :
    height c i j (parent c i j x) < height c i j x := by
  simp only [Circuit.trail,Finset.mem_erase,Finset.mem_univ,and_true] at hx
  have h₁ := up c i hx.1
  have h₂ := down c i hx.2
  have h₃ := bound c i (c.pred x)
  simp only [height,parent,left]
  by_cases h : rank c i x < rank c i j
  · simp only [ite_eq_left h,ite_eq_left (show rank c i (c.after x) < rank c i j by omega)]
    omega
  simp only [ite_eq_right h,ite_eq_right (show ¬rank c i (c.pred x) < rank c i j by omega)]
  omega

lemma forward (x : V) (hx : x ∈ c.trail i) :
    link c i j x ∈ rest i j ∧ child c i j (link c i j x) = x := by
  simp only [Circuit.trail,Finset.mem_erase,Finset.mem_univ,and_true] at hx
  have h₁ := up c i hx.1
  simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true,link,child,left]
  by_cases h : rank c i x < rank c i j
  · exact by simp [h,hx.2,show x ≠ j from fun e => h.ne (congrArg _ e)]
  have a : rank c i j < rank c i (c.pred x) := by omega
  have b : c.pred x ≠ j := fun e => a.ne (congrArg _ e.symm)
  have d : c.pred x ≠ i := fun e => hx.1 (c.pred.injective (by simpa using e))
  simp [h,b,d,a.not_gt]

lemma backward (ne : j ≠ i) (x : V) (hx : x ∈ rest i j) :
    child c i j x ∈ c.trail i ∧ link c i j (child c i j x) = x := by
  simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at hx
  have h₂ := down c i hx.2
  have hj := down c i ne
  have h₃ : rank c i x ≠ rank c i j := fun e => hx.1
    ((atRank c i x).symm.trans (by rw [e,atRank]))
  simp only [Circuit.trail,Finset.mem_erase,Finset.mem_univ,and_true,link,child,left]
  by_cases h : rank c i x < rank c i j
  · have d : x ≠ c.after i := by
      intro e
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card V ≠ 0 by have := c.size; omega)
      have b := bound c i j
      rw [e,← c.last i hm.symm,rankAt c i (by omega)] at h
      omega
    simp [h,hx.2,d]
  have a : ¬rank c i (c.after x) < rank c i j := by omega
  have b : c.after x ≠ c.after i := fun e => hx.2 (c.pred.symm.injective e)
  have d : c.after x ≠ i := fun e => by rw [e,root] at h₂; omega
  simp [h,b,d,a]

end
end CoulombR12.CycleTrace
