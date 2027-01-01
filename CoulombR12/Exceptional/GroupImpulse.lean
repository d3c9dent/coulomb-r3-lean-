import CoulombR12.Exceptional.Tail

/-! The small force outside close windows is a statement about the
actual Coulomb sum. The maximum with the small radius is used only
in the dominating scalar integrand. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move

variable {N Q G : ℝ} {S : GroupSystem k} {i j : Fin k}


def closeTimes (S : GroupSystem k) (i : Fin k) :=
  {t ∈ S.J | ∃ j ∈ S.partners i, S.r i j t ≤ halfScale S.N}

def pairForce (S : GroupSystem k) (i : Fin k) (t : ℝ) :=
  S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)

def major (S : GroupSystem k) (i : Fin k) (t : ℝ) :=
  ∑ j ∈ S.partners i, cutForce S.N (halfScale S.N) (S.r i j t)

lemma major_pos (S : GroupSystem k) (i : Fin k) (t : ℝ) : 0 ≤ major S i t :=
  Finset.sum_nonneg fun j _ => by have := S.hN; unfold cutForce; positivity

lemma major_int (S : GroupSystem k) (i : Fin k) :
    IntegrableOn (major S i) S.J := by
  unfold major
  exact integrable_finsetSum _ fun j _ => int_cut (p:=halfScale S.N) S i j (Real.rpow_pos_of_pos S.hN _)

lemma major_bound (o : Occ S n) (len : S.t₁-S.t₀ ≤ 1) (i : Fin k) :
    (∫ t in S.J, major S i t) ≤ k*((1+16*n)*quarter S.N) := by
  have np := S.hN
  have qp : 0 < quarter S.N := Real.rpow_pos_of_pos np _
  unfold major
  rw [integral_finsetSum _ fun j _ => int_cut (p:=halfScale S.N) S i j (Real.rpow_pos_of_pos S.hN _)]
  refine (Finset.sum_le_sum fun j hj => tail o (S.mem_partners.mp hj) len).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have card : (S.partners i).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

lemma norm_bound (ht : t ∈ S.J) (h : t ∉ closeTimes S i) : ‖pairForce S i t‖ ≤ major S i t := by
  have np := S.hN
  unfold pairForce major
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr np.le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have lt : halfScale S.N < S.r i j t := lt_of_not_ge fun y => h ⟨ht,j,hj,y⟩
  rw [norm_coulombK,cutForce,max_eq_right lt.le,one_div,mul_inv]
  exact le_rfl

theorem group_impulse (o : Occ S n) (len : S.t₁-S.t₀ ≤ 1)
    (hi : uIcc s t ⊆ S.J) (h : Disjoint (uIcc s t) (closeTimes S i)) :
    ‖∫ r in s..t, pairForce S i r‖ ≤ k*((1+16*n)*quarter S.N) := by
  have hsub := uIoc_subset_uIcc.trans hi
  have it : IntervalIntegrable (pairForce S i) volume s t :=
    ((S.coulombSum_continuousOn i).mono hi).intervalIntegrable
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_mono_on it.norm.def' ((major_int S i).mono_set hsub)
      measurableSet_uIoc ?_).trans ?_)
  · exact fun r hr => norm_bound (hsub hr) (disjoint_left.mp h (uIoc_subset_uIcc hr))
  exact (setIntegral_mono_set (major_int S i) (Eventually.of_forall (major_pos S i))
    hsub.eventuallySubset).trans (major_bound o len i)

end Application

end Exceptional
end
end CoulombR12
