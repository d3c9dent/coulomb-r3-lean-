import CoulombR12.PolyDetails.Stop

/-! The exact finite binary tree. Each split is reached from the root, including when N enters through the mesh floor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

def branches (X : TestGroup k) (δ C : ℝ) :=
  (dyadicNodes (ceiling X)).filter (fun p => ¬terminal X δ C p.1 p.2)

def nodes (X : TestGroup k) (δ C : ℝ) :=
  insert (0,0) (((branches X δ C).image (fun p => (p.1+1,2*p.2))) ∪
    (branches X δ C).image (fun p => (p.1+1,2*p.2+1)))

def leaves (X : TestGroup k) (δ C : ℝ) :=
  (nodes X δ C).filter (fun p => terminal X δ C p.1 p.2)

theorem node_bound (X : TestGroup k) (δ C : ℝ) :
    (nodes X δ C).card ≤ 1 + 2*(branches X δ C).card := by
  unfold nodes
  refine (Finset.card_insert_le _ _).trans ?_
  rw [add_comm _ 1,two_mul]
  exact Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

theorem branch_iff :
    (m,j) ∈ branches X δ C ↔ m ≤ ceiling X ∧ j < 2^m ∧ ¬ terminal X δ C m j := by
  simp [branches,mem_dyadicNodes,and_assoc]

theorem root (X : TestGroup k) (δ C : ℝ) : (0,0) ∈ nodes X δ C :=
  Finset.mem_insert_self ..

theorem children (h : (m,j) ∈ branches X δ C) :
    (m+1,2*j) ∈ nodes X δ C ∧ (m+1,2*j+1) ∈ nodes X δ C :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(m,j),h,rfl⟩)),
   Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m,j),h,rfl⟩))⟩

theorem branch_node (h : (m,j) ∈ branches X δ C) : (m,j) ∈ nodes X δ C := by
  obtain ⟨l,hj,f⟩ := branch_iff.mp h
  cases m with
  | zero =>
    have z : j = 0 := by simpa using hj
    exact z.symm ▸ root X δ C
  | succ m =>
    have w := children (branch_iff.mpr ⟨Nat.le_of_succ_le l,parent_index hj,mt (child hj) f⟩)
    rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with e | e
    · exact (congrArg (fun q => (m+1,q) ∈ nodes X δ C) e).mpr w.1
    · exact (congrArg (fun q => (m+1,q) ∈ nodes X δ C) e).mpr w.2

theorem branch_lt (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2) (h : (m,j) ∈ branches X δ C) :
    m < ceiling X ∧ j < 2^m := by
  obtain ⟨_,hj,f⟩ := branch_iff.mp h
  exact ⟨lt_of_not_ge fun l => f (short low hj (bound m j hj) (deepest X l)),hj⟩

theorem valid (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2) {p : ℕ × ℕ}
    (h : p ∈ nodes X δ C) : p.1 ≤ ceiling X ∧ p.2 < 2^p.1 := by
  rw [nodes,Finset.mem_insert,Finset.mem_union] at h
  rcases h with rfl | h | h
  · simp
  · obtain ⟨⟨m,j⟩,b,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,u⟩ := branch_lt low bound b
    change m+1 ≤ _ ∧ 2*j < 2^(m+1)
    rw [pow_succ]
    omega
  · obtain ⟨⟨m,j⟩,b,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,u⟩ := branch_lt low bound b
    change m+1 ≤ _ ∧ 2*j+1 < 2^(m+1)
    rw [pow_succ]
    omega

end
end CoulombR12.PolyDetails
