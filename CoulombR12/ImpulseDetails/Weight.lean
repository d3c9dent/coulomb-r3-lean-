import CoulombR12.ImpulseDetails.Variation

/-! Lemma l:weight in one statement with the maximum over labels, the sum over unordered pairs, bounded variation and both subset estimates. All constants precede the choice of the group. -/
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

def label (P : TestGroup k) (i : Fin k) :=
  bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) P.t₁ + bulkTotalVariation (P.u i) P.t₁

def pairSum (P : TestGroup k) :=
  ∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2 ∧ P.sim e.1 e.2),
    (bulkSupOn (fun t => (P.N * P.r e.1 e.2 t)⁻¹) P.t₁ + P.I_int e.1 e.2 P.J)

theorem weight (k₀ : ℕ) (L G A E : ℝ)
    (lp : 0 ≤ L) (gp : 0 ≤ G) (ap : 0 < A) (ep : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ k₀, 0 < k → ∀ P : TestGroup k,
      P.L₀ = L → P.G = G → P.C₀ = A → P.Emax = E →
      (∀ i, BoundedVariationOn (P.u i) P.J) ∧
      (⨆ i, label P i) + pairSum P ≤ C ∧
      ∀ i j, P.sim i j → ∀ B : Set ℝ, MeasurableSet B → B ⊆ P.J →
        P.I_int i j B ^ 2 ≤ C * P.W_int i j B / P.N ∧
        P.I_int i j B ≤ C * (P.D_int i j B / P.N) ^ ((1:ℝ)/3) := by
  obtain ⟨D,dp,u⟩ := lemma_weight_total k₀ L G A E lp gp ap ep
  obtain ⟨F,fp,v⟩ := TestGroup.lemma_1_2 k₀ L G A E lp gp ap ep
  refine ⟨max D F,dp.trans_le (le_max_left ..),?_⟩
  intro k hk kp P h₁ h₂ h₃ h₄
  have q := u k hk P h₁ h₂ h₃ h₄
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [GroupSystem.J,P.ht₀]
    exact (q i).1
  · let _ : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
    refine le_trans (b:=D) ?_ (le_max_left ..)
    exact (le_sub_iff_add_le).mp (ciSup_le fun i => (le_sub_iff_add_le).mpr (q i).2)
  intro i j ij B m sub
  obtain ⟨a,b⟩ := (v k hk P h₁ h₂ h₃ h₄).2.2.2.2 i j ij B m sub
  have np := P.hN
  have wp : 0 ≤ P.W_int i j B := by
    unfold TestGroup.W_int
    apply mul_nonneg (by positivity)
    exact setIntegral_nonneg m fun t ht => div_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (P.qScale_pos ij (sub ht)).le)
  have dn : 0 ≤ P.D_int i j B := mul_nonneg (inv_nonneg.mpr np.le)
    (integral_nonneg fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
  exact ⟨a.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) wp) np.le),
    b.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

end
end CoulombR12.ImpulseDetails
