import CoulombR12.ImpulseDetails.Ordered

/-! The minimum of the two impulse estimates holds for any measurable part of any occupied velocity shell, including Q=1. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

theorem square (m : MeasurableSet B) (sub : B ⊆ P.J) (ij : P.sim i j)
    (cp : 0 ≤ C) (qp : 0 < Q)
    (v : ∀ p : ℝ, 0 < p → volume (B ∩ {t | P.r i j t ≤ p}) ≤ ENNReal.ofReal (C*p/Q)) :
    P.I_int i j B ^ 2 ≤ 8*C * (P.D_int i j B / (P.N*Q)) := by
  have hc : ContinuousOn (P.r i j) P.J := ((P.hx_cont i).sub (P.hx_cont j)).norm
  have mr : Measurable (B.indicator (P.r i j)) :=
    (hc.mono sub).measurable_piecewise (continuousOn_const (c:=(0:ℝ))) m
  have b := (ordered m mr (fun t ht => P.hsep i j ij.1 ij.2 t (sub ht)) cp qp v).2
  have nn (ν : ℕ) : 0 ≤ ∫ t in B, (P.r i j t ^ ν)⁻¹ :=
    integral_nonneg fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  rw [← integral_to_real sub ij 2,← integral_to_real sub ij 3,
    ← ENNReal.ofReal_pow (nn 2),← ENNReal.ofReal_mul (by positivity)] at b
  have a := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (nn 3))).mp b
  unfold TestGroup.I_int TestGroup.D_int
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq ?_
  ring

theorem shell (k₀ : ℕ) (L G A E : ℝ)
    (lp : 0 ≤ L) (gp : 0 ≤ G) (ap : 0 < A) (ep : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ k₀, ∀ P : TestGroup k,
      P.L₀ = L → P.G = G → P.C₀ = A → P.Emax = E →
        ∀ i j, P.sim i j → ∀ Q : ℝ, 0 < Q → Q ≤ 1 →
        ∀ B : Set ℝ, MeasurableSet B → B ⊆ P.J →
        (∀ t ∈ B, Q/2 < P.qScale i j t ∧ P.qScale i j t ≤ Q) →
        P.I_int i j B ≤ C * min Q (Real.sqrt (P.D_int i j B / (P.N*Q))) := by
  obtain ⟨D,dp,u⟩ := TestGroup.lemma_1_2_with_scale_impulse k₀ L G A E lp gp ap ep
  obtain ⟨F,fp,v⟩ := TestGroup.shell_volume_bound k₀ L G A E lp gp ap ep
  let C := max D (Real.sqrt (8*F))
  refine ⟨C,dp.trans_le (le_max_left ..),?_⟩
  intro k hk P h₁ h₂ h₃ h₄ i j ij Q qp q₁ B m sub b
  have a := (u k hk P h₁ h₂ h₃ h₄).2.2.2.2.2 i j ij B m sub Q qp.le (fun t ht => (b t ht).2)
  have c := square m sub ij fp.le qp (fun p hp => (measure_mono
    (fun t (ht : t ∈ B ∩ {s | P.r i j s ≤ p}) => show t ∈ {t ∈ P.J | Q / 2 < P.qScale i j t ∧ P.qScale i j t ≤ Q ∧ P.r i j t ≤ p}
      from ⟨sub ht.1,(b t ht.1).1,(b t ht.1).2,ht.2⟩)).trans
        (v k hk P h₁ h₂ h₃ h₄ i j ij Q qp q₁ p hp))
  have l := (Real.le_sqrt_of_sq_le c)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 8*F)] at l
  rw [mul_min_of_nonneg _ _ (dp.le.trans (le_max_left ..))]
  exact le_min (a.trans (mul_le_mul_of_nonneg_right (le_max_left ..) qp.le))
    (l.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))

end
end CoulombR12.ImpulseDetails
