import CoulombR12.Wide.Grid

/-! Count the projection cells and the short fibres on a general rectangle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SharpMinor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist line_volume lineCost card_grid)
variable {T R M p : ℝ} {j y : R3}

theorem grid_volume (rn : 0 ≤ R) (tn : 0 ≤ T) (pp : 0 < p) (pu : p ≤ 1)
    {H : ℝ → ℝ → Prop} {U : Set ℝ}
    (hit : ∀ r ∈ U, |r| ≤ R ∧ ∃ t, |t| ≤ T ∧ H r t)
    (narrow : ∀ s t r a, H r s → H a t → |t-s| ≤ p^(0.0013:ℝ) → |a-r| ≤ p^(0.4338:ℝ) →
      |a-r| ≤ p^(0.5685:ℝ)) :
    volume U ≠ ⊤ ∧ volume.real U ≤ lineCost R T * p^(0.1334:ℝ) := by
  let x := p^(0.4338:ℝ)
  let y := p^(0.0013:ℝ)
  have xp : 0 < x := Real.rpow_pos_of_pos pp _
  have yp : 0 < y := Real.rpow_pos_of_pos pp _
  let F := (grid R x) ×ˢ (grid T y)
  let E (i : ℕ × ℕ) := {r | |r| ≤ R ∧ cell R x r = i.1 ∧
    ∃ t, |t| ≤ T ∧ cell T y t = i.2 ∧ H r t}
  have sub : U ⊆ ⋃ i ∈ F, E i := by
    intro r z
    obtain ⟨a,t,b,h⟩ := hit r z
    exact mem_iUnion₂.mpr ⟨(cell R x r,cell T y t),
      Finset.mem_product.mpr ⟨cell_mem a xp,cell_mem b yp⟩,a,rfl,t,b,rfl,h⟩
  have e (i : ℕ × ℕ) : volume (E i) ≠ ⊤ ∧ volume.real (E i) ≤ 2*p^(0.5685:ℝ) := by
    apply line_volume (by positivity)
    rintro r ⟨a,l,s,u,g,h⟩ r' ⟨b,m,t,v,k,j⟩
    exact narrow _ _ _ _ h j (cell_dist u v yp (g.trans k.symm))
      (cell_dist a b xp (l.trans m.symm))
  have b := measure_biUnion_lt_top (μ:=volume) (f:=E) F.finite_toSet (fun i _ => (e i).1.lt_top)
  refine ⟨((measure_mono sub).trans_lt b).ne,?_⟩
  refine ((measureReal_mono sub b.ne).trans (measureReal_biUnion_finset_le F E)).trans
    ((Finset.sum_le_sum fun i _ => (e i).2).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,show F = ((grid R x) ×ˢ (grid T y)) from rfl,Finset.card_product,Nat.cast_mul]
  have a := card_grid rn xp (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.4338))
  have c := card_grid tn yp (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.0013))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul a c (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  unfold lineCost x y
  rw [show (0.1334:ℝ)=0.5685-(0.4338+0.0013) by norm_num,Real.rpow_sub pp,Real.rpow_add pp]
  field_simp

lemma small_fibre (tn : 0 ≤ T) (pp : 0 < p) (pu : p ≤ 1) {U : Set ℝ}
    (hit : ∀ t ∈ U, |t| ≤ T)
    (narrow : ∀ s ∈ U, ∀ t ∈ U, |t-s| ≤ p^(0.0013:ℝ) → |t-s| ≤ p^(0.9988:ℝ)) :
    volume U ≠ ⊤ ∧ volume.real U ≤ (2*T+1)*2 * p^(0.9975:ℝ) := by
  let y := p^(0.0013:ℝ)
  have yp : 0 < y := Real.rpow_pos_of_pos pp _
  let E (i : ℕ) := {t | t ∈ U ∧ cell T y t = i}
  have sub : U ⊆ ⋃ i ∈ grid T y, E i := fun t h =>
    mem_iUnion₂.mpr ⟨cell T y t,cell_mem (hit t h) yp,h,rfl⟩
  have e (i : ℕ) : volume (E i) ≠ ⊤ ∧ volume.real (E i) ≤ 2*p^(0.9988:ℝ) := by
    apply line_volume (by positivity)
    rintro s ⟨h,g⟩ t ⟨j,k⟩
    exact narrow s h t j (cell_dist (hit s h) (hit t j) yp (g.trans k.symm))
  have b := measure_biUnion_lt_top (μ:=volume) (f:=E) (grid T y).finite_toSet
    (fun i _ => (e i).1.lt_top)
  refine ⟨((measure_mono sub).trans_lt b).ne,?_⟩
  refine ((measureReal_mono sub b.ne).trans (measureReal_biUnion_finset_le (grid T y) E)).trans
    ((Finset.sum_le_sum fun i _ => (e i).2).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have c := card_grid tn yp (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.0013))
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
  unfold y
  rw [show (0.9975:ℝ)=0.9988-0.0013 by norm_num,Real.rpow_sub pp]
  field_simp

end
end CoulombR12.SharpMinor
