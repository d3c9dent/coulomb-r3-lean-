import CoulombR12.Exceptional.Defect
import CoulombR3.Section1.Occupation

/-! Applying the slow alternative of the occupation proposition.
At radius p and speed Q with N Q² p = 1 the speed of the
interacting pair need not enter the estimate. -/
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


def third (N : ℝ) := N ^ (-(1/3 : ℝ))
def quarter (N : ℝ) := N ^ (-(1/4 : ℝ))
def halfScale (N : ℝ) := N ^ (-(1/2 : ℝ))

lemma third_cube (hn : 0 < N) : N * (third N)^3 = 1 := by
  unfold third
  rw [←Real.rpow_mul_natCast hn.le,show -(1/3:ℝ)*(↑(3:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']

lemma quarter_eq (hn : 0 < N) :
    N * (quarter N)^2 * halfScale N = 1 ∧ halfScale N / quarter N = quarter N := by
  unfold quarter halfScale
  rw [←Real.rpow_mul_natCast hn.le,show -(1/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2:ℝ) by norm_num,
    mul_assoc,←Real.rpow_add hn,show -(1/2:ℝ)+ -(1/2:ℝ) = -1 by norm_num,Real.rpow_neg_one,
    mul_inv_cancel₀ hn.ne',←Real.rpow_sub hn,show -(1/2:ℝ) - -(1/4:ℝ) = -(1/4:ℝ) by norm_num]
  exact ⟨rfl,rfl⟩

lemma speed_order (hn : 1 ≤ N) : third N ≤ quarter N :=
  Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

def Occ (S : GroupSystem k) (n : ℕ) :=
  ∀ (i j : Fin k), S.sim i j → ∀ p Q : ℝ, 0 < p → 0 < Q →
    third S.N / 2 ≤ Q → S.N * Q^2*p = 1 →
      CoveredByIntervals {t ∈ S.J | S.r i j t ≤ p} n (p/Q)

theorem occupied (k₀ : ℕ) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    ∃ n : ℕ, ∀ k ≤ k₀, ∀ S : GroupSystem k, S.L₀ = L → S.t₁-S.t₀ ≤ 1 →
      (∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ G * third S.N) →
      (∀ i, ∀ t ∈ S.J, S.B i t = 0) → Occ S n := by
  obtain ⟨n,H⟩ := proposition_1_1 k₀ L G 0 (1/2) hL hG le_rfl (by norm_num)
  refine ⟨n,?_⟩
  intro k hk S el l g b i j ij p Q _ qp q h
  have np := S.hN
  have cm : 1/2 / (S.N * Q^2) ≤ p := by
    rw [div_le_iff₀ (by positivity),mul_comm p,h]; norm_num
  have eb (i) : (∫ t in S.t₀..S.t₁, ‖S.B i t‖) ≤ 0 * Q := by
    have e : (∫ t in S.t₀..S.t₁, ‖S.B i t‖) = ∫ _t in S.t₀..S.t₁, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le S.ht] at ht
      simp [b i t ht]
    simp [e]
  have ee : 1/2 * S.N ^ (-(1/3:ℝ)) ≤ Q := by unfold third at q; linarith
  apply CoveredByIntervals.mono_set _ (H k hk S p Q el l ee cm g eb i j ij.2)
  rintro t ⟨ht,hx⟩
  exact ⟨ht,hx,Or.inr ⟨ij,(mul_le_mul_of_nonneg_left hx (by positivity :
    0 ≤ S.N*Q^2)).trans_eq h⟩⟩

lemma hit_cover (hn : 1 ≤ S.N) (o : Occ S n) (i : Fin k) :
    CoveredByIntervals {t ∈ S.J | ∃ j ∈ S.partners i, S.r i j t ≤ halfScale S.N}
      (k*n) (quarter S.N) := by
  have np := S.hN
  have qp : 0 < quarter S.N := Real.rpow_pos_of_pos np _
  have v := quarter_eq np
  let E (j : Fin k) := {t ∈ S.J | j ∈ S.partners i ∧ S.r i j t ≤ halfScale S.N}
  have b (j : Fin k) : CoveredByIntervals (E j) n (quarter S.N) := by
    by_cases ij : j ∈ S.partners i
    · have h := o i j (S.mem_partners.mp ij) (halfScale S.N) (quarter S.N) (Real.rpow_pos_of_pos np _) qp
        (by linarith [speed_order hn]) v.1
      rw [v.2] at h
      exact CoveredByIntervals.mono_set (E₁:=E j) (E₂:={t ∈ S.J | S.r i j t ≤ halfScale S.N}) (fun _ ht => ⟨ht.1,ht.2.2⟩) h
    · have e : E j = ∅ := by ext x; simp [E,ij]
      rw [e]
      exact CoveredByIntervals.mono_card (Nat.zero_le _) (CoveredByIntervals.empty _)
  apply CoveredByIntervals.mono_set _ (CoveredByIntervals.biUnion_fin_const b)
  rintro t ⟨ht,j,ij,h⟩
  exact mem_iUnion.mpr ⟨j,ht,ij,h⟩

end Application

end Exceptional
end
end CoulombR12
