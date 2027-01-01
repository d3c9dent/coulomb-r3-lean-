import CoulombR12.TreeDetails.Binomial

/-! Converting the binomial estimate into a factorial with the printed constant 101. -/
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

lemma price (hm : 0 < m) (rh : r ≤ 101*m) (u : 0 ≤ U) :
    2^r / (m:ℝ)^r * ((⌊(m:ℝ)*U⌋₊+r).choose r:ℝ) ≤ (2*(U+101))^r / r.factorial := by
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have a := Nat.floor_le (mul_nonneg mp.le u)
  have b : (r:ℝ) ≤ 101*m := by exact_mod_cast rh
  have d : ((⌊(m:ℝ)*U⌋₊+r:ℕ):ℝ) ≤ m*(U+101) := by
    rw [Nat.cast_add]
    linarith
  refine (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div r (⌊(m:ℝ)*U⌋₊+r))
    (by positivity : 0 ≤ 2^r / (m:ℝ)^r)).trans ?_
  calc
    _ ≤ 2^r / (m:ℝ)^r * ((m*(U+101))^r / (r.factorial:ℝ)) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow]; field_simp

lemma comp_height (D : SimpleGraph V) : (comparisons D).card ≤ height D :=
  (Finset.card_le_card compare_sub).trans (le_max_right _ _)

theorem factorial (tr : D.IsTree) (hm : 0 < m) (hh : height D ≤ 101*m) (u : 0 ≤ U) :
    prob D m U ≤ (2*(U+101))^(comparisons D).card / (comparisons D).card.factorial :=
  (binomial tr hm U).trans (price hm ((comp_height D).trans hh) u)

end
end CoulombR12.TreeDetails
