import CoulombR12.PolyDetails.Branches

/-! The parent of a positive-level node was split. Every subinterval of a terminal interval passes the same tests. -/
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

theorem parent (h : (m+1,j) ∈ nodes X δ C) : (m,j/2) ∈ branches X δ C := by
  rw [nodes,Finset.mem_insert,Finset.mem_union] at h
  rcases h with h | h | h
  · simp at h
  · obtain ⟨⟨u,v⟩,b,e⟩ := Finset.mem_image.mp h
    have e₁ : u = m := by simpa using congrArg Prod.fst e
    have e₂ : 2*v = j := congrArg Prod.snd e
    rwa [←e₁,show j/2 = v by omega]
  · obtain ⟨⟨u,v⟩,b,e⟩ := Finset.mem_image.mp h
    have e₁ : u = m := by simpa using congrArg Prod.fst e
    have e₂ : 2*v+1 = j := congrArg Prod.snd e
    rwa [←e₁,show j/2 = v by omega]

def inner (s : ℝ) (p : ℕ × ℕ) := Ioo (dyadicLeft s p.1 p.2) (dyadicRight s p.1 p.2)

theorem terminal_of_subset {m' j' : ℕ} (ok : terminal X δ C m j) (hj : j < 2^m)
    (sub : dyadInterval X.t₁ m' j' ⊆ dyadInterval X.t₁ m j) :
    terminal X δ C m' j' := by
  have l := dyadicLeft_le_right (horizon X) m' j'
  have v : value X m' j' ≤ value X m j :=
    scale_mono l sub (dyad_sub X hj)
  have w : width X m' ≤ width X m := by
    unfold width
    rw [←dyadic_length X.t₁ m' j',←dyadic_length X.t₁ m j]
    rw [dyadInterval_eq_Icc_dyadic,dyadInterval_eq_Icc_dyadic] at sub
    exact sub_le_sub (sub (right_mem_Icc.mpr l)).2 (sub (left_mem_Icc.mpr l)).1
  exact ⟨w.trans ok.1,(mul_le_mul (pow_le_pow_left₀ (width_nn X m') w _) v
    ((add_nonneg zero_le_one X.hL₀).trans (scale_eq (sub.trans (dyad_sub X hj)) l).2.1) (sq_nonneg _)).trans ok.2⟩

end
end CoulombR12.PolyDetails
