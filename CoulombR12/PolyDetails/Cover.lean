import CoulombR12.PolyDetails.Branches

/-! Descent terminates at a leaf covering each time. For a singleton the tree is exactly its root. -/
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

theorem descend (h : t ∈ dyadInterval s m j) :
    t ∈ dyadInterval s (m+1) (2*j) ∨ t ∈ dyadInterval s (m+1) (2*j+1) := by
  rw [dyadInterval_eq_Icc_dyadic] at h
  rw [dyadInterval_eq_Icc_dyadic,dyadInterval_eq_Icc_dyadic,dyadicLeft_left_child,dyadicRight_right_child]
  have mid : dyadicRight s (m+1) (2*j) = dyadicLeft s (m+1) (2*j+1) := by
    unfold dyadicLeft dyadicRight
    push_cast
    rfl
  rw [mid]
  rcases le_total t (dyadicLeft s (m+1) (2*j+1)) with l | l
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨l,h.2⟩

theorem from_node (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2)
    (h : (m,j) ∈ nodes X δ C) (x : t ∈ dyadInterval X.t₁ m j) {d : ℕ}
    (top : ceiling X ≤ m+d) :
    ∃ p ∈ leaves X δ C, t ∈ dyadInterval X.t₁ p.1 p.2 := by
  induction d generalizing m j with
  | zero =>
    have w := (valid low bound h).2
    exact ⟨(m,j),Finset.mem_filter.mpr ⟨h,short low w (bound m j w) (deepest X top)⟩,x⟩
  | succ d ih =>
    by_cases z : terminal X δ C m j
    · exact ⟨(m,j),Finset.mem_filter.mpr ⟨h,z⟩,x⟩
    have q := valid low bound h
    obtain ⟨l,r⟩ := children (branch_iff.mpr ⟨q.1,q.2,z⟩)
    rcases descend x with a | b
    · exact ih l a (by omega)
    · exact ih r b (by omega)

theorem cover (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2)
    (ht : t ∈ Icc 0 X.t₁) :
    ∃ p ∈ leaves X δ C, t ∈ dyadInterval X.t₁ p.1 p.2 :=
  from_node low bound (root X δ C) (by simpa [dyadInterval] using ht) (d:=ceiling X) (by simp)

theorem singleton (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2) (s₀ : X.t₁ = 0) :
    branches X δ C = ∅ ∧ nodes X δ C = {(0,0)} ∧ leaves X δ C = {(0,0)} := by
  have ok (m j : ℕ) (hj : j < 2^m) : terminal X δ C m j := by
    refine short low hj (bound m j hj) ?_
    simp [width,s₀,X.hN.le]
  have e : branches X δ C = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    rintro ⟨m,j⟩ h
    obtain ⟨_,hj,g⟩ := branch_iff.mp h
    exact g (ok m j hj)
  have z : nodes X δ C = {(0,0)} := by simp [nodes,e]
  exact ⟨e,z,by simp [leaves,z,ok 0 0 (by simp)]⟩

end
end CoulombR12.PolyDetails
