import CoulombR12.KeplerVolume.Local

/-! Control both components of one signed symplectic Euler step. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

lemma factor (m : 0 ≤ M) (d : 0 ≤ δ) (e : 0 ≤ ε) (p : 0 ≤ h) (u : h ≤ 1) :
    let b := δ+(M*δ+ε)*h
    max (δ+(b+2*ε)*h) b + ε ≤ (δ+ε)*Real.exp ((M+3)*h) := by
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [← max_add_add_right]
  apply max_le
  · have j := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (show 0 ≤ M*δ+ε by positivity) u) p
    linarith only [j,mul_nonneg (mul_nonneg m e) p,mul_nonneg d p]
  linarith only [mul_nonneg (mul_nonneg m e) p,mul_nonneg d p,mul_nonneg e p]

lemma local_error (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) (p : 0 < ρ)
    (lo : 2*ρ ≤ ‖K.z a‖) (good : ‖z-state K a‖ ≤ ρ)
    (ep : 0 < ε) (acc : accurate K a b ε) (short : |b-a| ≤ 1) :
    ‖step K.N (b-a) z-state K b‖+ε ≤
      (‖z-state K a‖+ε)*Real.exp ((slope K.N ρ+3)*|b-a|) := by
  have v := vel ha hb p lo good acc
  have i := rectangle (K.hv_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    (fun t ht => (norm_sub_le_norm_sub_add_norm_sub (kick K.N (b-a) z).2 (K.v b) (K.v t)).trans
      (add_le_add v (show ‖K.v b - K.v t‖ ≤ 2*ε by
        have j := acc.1 _ right_mem_uIcc
        rw [norm_sub_rev] at j
        exact (norm_sub_le_norm_sub_add_norm_sub _ (K.v a) _).trans
          ((add_le_add j (acc.1 t ht)).trans_eq (two_mul _).symm))))
  refine le_trans ?_ (factor (slope_nn K.N p) (norm_nonneg (z-state K a)) ep.le
    (abs_nonneg (b-a)) short)
  apply add_le_add_left
  rw [Prod.norm_def (step _ _ _ - _)]
  apply max_le_max _ v
  change ‖z.1 + (b-a) • (kick K.N (b-a) z).2 - K.z b‖ ≤ _
  rw [show z.1 + (b-a) • (kick K.N (b-a) z).2 - K.z b =
    z.1-K.z a + ((b-a) • (kick K.N (b-a) z).2 - (K.z b-K.z a)) by abel,K.hz_int a ha b hb]
  exact (norm_add_le ..).trans (add_le_add
    (show ‖z.1-K.z a‖ ≤ ‖z-state K a‖ from le_max_left ..) i)

end
end CoulombR12.KeplerVolume
