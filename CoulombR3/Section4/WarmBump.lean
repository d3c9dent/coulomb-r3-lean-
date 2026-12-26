import CoulombR3.Section4.DilutionTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
abbrev Scales := Fin 3 → ℝ
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def quad (A : Scales) (u : R3) := ∑ i, (u i)^2 / (A i)^2
def radiusSq (A D : Scales) (z : PhasePoint) := quad A z.1 + quad D z.2
def bump (A D : Scales) (z : PhasePoint) := expNegInvGlue (1-radiusSq A D z)

lemma q_nonneg (A : Scales) (u : R3) : 0 ≤ quad A u :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma q_term (A : Scales) (u : R3) (i : Fin 3) :
    (u i)^2/(A i)^2 ≤ quad A u :=
  Finset.single_le_sum (f:=fun j => (u j)^2/(A j)^2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

@[simp] lemma q_zero (A : Scales) : quad A 0 = 0 := by simp [quad]

lemma q_eq (ha : ∀ i, 0 < A i) {x : R3} (h : quad A x = 0) : x = 0 := by
  ext i
  have a := (q_term A x i).trans_eq h
  have p := ha i
  have d := (div_le_iff₀ (by positivity : 0 < (A i)^2)).mp a
  rw [zero_mul] at d
  exact sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _))

lemma q_smul (A : Scales) (c : ℝ) (x : R3) : quad A (c • x) = c^2 * quad A x := by
  simp only [quad,PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,mul_div_assoc]

lemma q_smooth (A : Scales) : ContDiff ℝ ∞ (quad A) := by
  apply ContDiff.sum
  intro i _
  have c : ContDiff ℝ ∞ (fun x : R3 => x i) := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  exact (c.pow 2).div_const _

lemma bump_smooth (A D : Scales) : ContDiff ℝ ∞ (bump A D) :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub (((q_smooth A).comp contDiff_fst).add ((q_smooth D).comp contDiff_snd)))

lemma bump_pos (A D : Scales) (z : PhasePoint) :
    0 < bump A D z ↔ radiusSq A D z < 1 := by
  unfold bump
  rw [lt_iff_le_and_ne,ne_comm,ne_eq,expNegInvGlue.zero_iff_nonpos,not_le,
    and_iff_right (expNegInvGlue.nonneg _),sub_pos]

lemma q_bounded (ha : ∀ i, 0 < A i) {x : R3} (h : quad A x ≤ 1) :
    x ∈ closedBall (0:R3) (Real.sqrt (∑ i, (A i)^2)) := by
  rw [mem_closedBall_zero_iff,Real.le_sqrt (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact (div_le_one (pow_pos (ha i) _)).mp ((q_term A x i).trans h)

lemma bump_compact (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) :
    HasCompactSupport (bump A D) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:R3) (Real.sqrt (∑ i, (A i)^2))).prod
      (isCompact_closedBall (0:R3) (Real.sqrt (∑ i, (D i)^2)))) ?_
  intro z hz
  have k := (bump_pos A D z).mp (lt_of_le_of_ne (expNegInvGlue.nonneg _) (Ne.symm hz))
  unfold radiusSq at k
  exact ⟨q_bounded ha ((le_add_of_nonneg_right (q_nonneg _ _)).trans k.le),
    q_bounded hd ((le_add_of_nonneg_left (q_nonneg _ _)).trans k.le)⟩

end
end CoulombR3.Section4.Warm
