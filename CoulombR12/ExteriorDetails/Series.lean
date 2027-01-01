import CoulombR12.WordDetails.Support

/-! Split at n=R, including k=0 in the exponential tail exactly as in the displayed estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

def splitSum (R : ℕ) (x t : ℝ) :=
  (∑ n ∈ Finset.Icc 1 R, x^n) + x^(R+1)*Real.exp (t*x)

theorem factorial_split (R n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (∑ i ∈ Finset.Icc 1 n, x^i*walkLn R i t) ≤ splitSum R x t := by
  let U := Finset.Icc 1 n
  have eq : (∑ i ∈ U, x^i*walkLn R i t) =
      (∑ i ∈ U with i ≤ R, x^i*walkLn R i t) +
      ∑ i ∈ U with ¬ i ≤ R, x^i*walkLn R i t :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  change (∑ i ∈ U, _) ≤ _
  rw [eq,splitSum]
  apply add_le_add
  · have sub : U.filter (· ≤ R) ⊆ Finset.Icc 1 R := by
      intro i hi
      obtain ⟨m,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp m).1,h⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => x^i) sub
      (fun _ _ _ => by positivity))
    exact Finset.sum_le_sum fun i hi => by
      rw [(WordDetails.remaining R i t).2.2 (Nat.le_succ_of_le (Finset.mem_filter.mp hi).2),mul_one]
  · let A := U.filter fun i => ¬ i ≤ R
    let k := fun i => i-(R+1)
    let f := fun j : ℕ => (t*x)^j/(j.factorial:ℝ)
    have e (i) (h : i ∈ A) : R+1+k i = i :=
      Nat.add_sub_cancel' (not_le.mp (Finset.mem_filter.mp h).2)
    have term (i) (h : i ∈ A) : x^i*walkLn R i t ≤ x^(R+1)*f (k i) := by
      have z := walkLn_le_pow_div_factorial R i ht
      rw [show walkJn R i = k i by unfold walkJn k;omega] at z
      refine (mul_le_mul_of_nonneg_left z (pow_nonneg hx i)).trans_eq ?_
      have a : x^i = x^(R+1)*x^(k i) := by rw [←pow_add,e i h]
      rw [a];unfold f
      rw [mul_pow];ring
    have sub : A.image k ⊆ Finset.range (n+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      exact Finset.mem_range.mpr (by have := e i hi;omega)
    refine (Finset.sum_le_sum term).trans ?_
    rw [←Finset.mul_sum,←Finset.sum_image (f:=f) (g:=k) (s:=A) (by
      intro i hi j hj h
      exact (e i hi).symm.trans ((congrArg (R+1+·) h).trans (e j hj)))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold f;positivity)).trans
      (Real.sum_le_exp_of_nonneg (by positivity) _)

theorem split_le (R : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    splitSum R x t ≤ ((R:ℝ)+1)*(1+x)^(R+1)*Real.exp (t*x) := by
  have hi : ∑ i ∈ Finset.Icc 1 R, x^i ≤ ∑ _i ∈ Finset.Icc 1 R, (1+x)^(R+1) :=
    Finset.sum_le_sum fun i h => (pow_le_pow_left₀ hx (by linarith : x ≤ 1+x) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ_of_le (Finset.mem_Icc.mp h).2))
  simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at hi
  have p : 1 ≤ Real.exp (t*x) := Real.one_le_exp_iff.mpr (by positivity)
  refine (add_le_add (hi.trans (le_mul_of_one_le_right (by positivity) p))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith : x ≤ 1+x) (R+1))
      (Real.exp_pos (t*x)).le)).trans_eq (by ring)

end
end CoulombR12.ExteriorDetails
