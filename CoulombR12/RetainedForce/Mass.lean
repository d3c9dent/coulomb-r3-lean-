import CoulombR12.RetainedForce.Radial

/-! Global impulse and the exterior tail. Both estimates are independent of the unseen Kepler minimum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

lemma force_bound (cp : 0 < c) (pp : 0 < p) (qp : 0 < q) (s t : ℝ) :
    ‖force K s c p q t‖ ≤ (K.N*c^2)⁻¹ * weight s p q t := by
  have np := K.hN
  by_cases h : t ∈ keep K s c p q
  · have z := (kept h).2
    rw [at_date h,norm_smul,Real.norm_of_nonneg (by positivity),norm_coulombK,
      weight,one_div,←mul_inv,←mul_inv]
    exact inv_anti₀ (by positivity)
      (by rw [mul_assoc K.N,←mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) np.le)
  rw [force,indicator_of_notMem h,norm_zero]
  unfold weight
  positivity

lemma mass (hs : s ∈ Icc 0 K.T) (cp : 0 < c) (pp : 0 < p) (qp : 0 < q) :
    Prescribed.spent (force K s c p q) K.T ≤ 2/(K.N*c^2*p*q) := by
  have np := K.hN
  exact (integrate hs pp qp (int K s c p q).norm measurableSet_Icc Subset.rfl
    (by positivity : 0 ≤ (K.N*c^2)⁻¹) (fun t _ => force_bound cp pp qp s t)).trans_eq (by ring)

lemma far (cp : 0 < c) (pp : 0 < p) (qp : 0 < q) (hp : 0 < H) (h : H ≤ |t-s|) :
    ‖force K s c p q t‖ ≤ (K.N*c^2)⁻¹ * 4 * weight s (q*H) q t := by
  have np := K.hN
  refine (force_bound cp pp qp s t).trans ?_
  rw [mul_assoc,weight,weight]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
  have b : q*H+q*|t-s| ≤ 2*(p+q*|t-s|) := by linarith [mul_le_mul_of_nonneg_left h qp.le]
  exact (pow_le_pow_left₀ (by positivity) b 2).trans_eq (by ring)

lemma outside {S : Set ℝ} (hs : s ∈ Icc 0 K.T)
    (cp : 0 < c) (pp : 0 < p) (qp : 0 < q) (hp : 0 < H)
    (ms : MeasurableSet S) (sub : S ⊆ Icc 0 K.T) (u : ∀ t ∈ S, H ≤ |t-s|) :
    (∫ t in S, ‖force K s c p q t‖) ≤ 8/(K.N*c^2*q^2*H) := by
  have np := K.hN
  exact (integrate hs (mul_pos qp hp) qp ((int K s c p q).mono_set sub).norm ms sub
    (by positivity : 0 ≤ (K.N*c^2)⁻¹ * 4)
    (fun t ht => far cp pp qp hp (u t ht))).trans_eq (by ring)

end
end CoulombR12.RetainedForce
