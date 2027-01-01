import CoulombR12.TreeDetails.Partition

/-! Fixed-size coefficient with no extra factor for a colouring or a missing layer. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

theorem coefficient (hm : 0 < m) (hn : Fintype.card V ≤ 101*m) (u : 0 ≤ U) (hz : 0 ≤ z)
    (h j l : ℕ) :
    z^(Fintype.card V)/(Fintype.card V).factorial * batch V m U ![h,j,l] ≤
      if 1 ≤ h ∧ h+j+l = Fintype.card V then term (constant U) z h j l else 0 := by
  by_cases nz : batch V m U ![h,j,l] = 0
  · rw [nz,mul_zero]
    split
    · exact term_nn u hz h j l
    · exact le_rfl
  have r : 1 ≤ h ∧ h+j+l = Fintype.card V := batch_nonzero nz
  rw [ite_eq_left r]
  refine (mul_le_mul_of_nonneg_left (batch_le hm hn u ![h,j,l])
    (by positivity : 0 ≤ z^(Fintype.card V)/(Fintype.card V).factorial)).trans (le_of_eq ?_)
  change _ * ((Fintype.card V).factorial /
      (h.factorial*(j.factorial:ℝ)*l.factorial) * ((4*constant U)^h*(h:ℝ)^j*(j:ℝ)^l)) = _
  rw [term,←r.2,pow_add,pow_add]
  simp only [mul_pow]
  field_simp

theorem fixed_size {n L : ℕ} (hm : 0 < m) (hn : n ≤ 101*m) (hl : n ≤ L) (u : 0 ≤ U) (hz : 0 ≤ z) :
    z^n/n.factorial * sizeMass m n U ≤
      ∑ h ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1), ∑ l ∈ Finset.range (L+1),
        if 1 ≤ h ∧ h+j+l = n then term (constant U) z h j l else 0 := by
  rw [sizeMass,partition (Fin n) m U (by simpa using hl : Fintype.card (Fin n) ≤ L)]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  simpa only [Fintype.card_fin] using
    coefficient (V:=Fin n) hm (by simpa using hn) u hz h j l

end
end CoulombR12.TreeDetails
