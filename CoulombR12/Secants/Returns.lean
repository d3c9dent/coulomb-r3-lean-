import CoulombR12.Secants.Averaged
import CoulombR12.Returns.Unit

/-! The integrated shooting criterion implies (W), with unit weights under global rank two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Set Test}
open Returns.Overlap (Family common common_meas)
open CoulombR12.Units (tests_domain domain_meas)

theorem absorb {β : ℝ} (hp : 0 < p) (hu : p ≤ 1) (b : 0 < β) :
    cost p ≤ (1+β⁻¹) * p ^ ((3:ℝ)-β) := by
  have j : 1 ≤ p^(-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu
    (neg_nonpos.mpr b.le)
  have l := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (-β))
  rw [Real.log_rpow hp] at l
  have w : |Real.log p| ≤ β⁻¹ * p^(-β) := by
    rw [abs_of_nonpos (Real.log_nonpos hp.le hu),le_inv_mul_iff₀ b]
    linarith
  rw [cost,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_ofNat]
  exact (mul_le_mul_of_nonneg_left (add_le_add j w) (pow_nonneg hp.le 3)).trans_eq (by ring)

theorem only_on (P : Density T) {W : Weights} (m : MeasurableSet K)
    (s : ∀ z ∉ K, W.Γ z = 0) (R d p : ℝ) :
    weighted W P R d 1 p ≤ (tests T R d).real (restricted P K p) := by
  let ν := (tests T R d).restrict (hit P p)
  let J := restricted P K p
  have mJ := restricted_meas P m p
  have t : (∫ a, pairWeight W P 1 a ∂ν) ≤ (∫ a, J.indicator (fun _ => (1:ℝ)) a ∂ν) := by
    refine integral_mono_ae (weight_integrable W P zero_le_one _ _).integrableOn
      ((integrable_const _).indicator mJ) ?_
    filter_upwards [ae_restrict_mem (μ:=tests T R d) (hit_closed P p).measurableSet]
      with a ha
    by_cases j : a ∈ J
    · rw [indicator_of_mem j]
      exact weight_bound W P zero_le_one a
    rw [indicator_of_notMem j,pairWeight,Real.rpow_one]
    by_cases k : pre P a.1.1 a.2.1 ∈ K
    · rw [s _ (fun u => j ⟨ha,k,u⟩),mul_zero]
    rw [s _ k,zero_mul]
  rw [integral_indicator mJ,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply mJ,inter_eq_self_of_subset_left
      (show restricted P K p ⊆ hit P p from inter_subset_left)] at t
  exact t

theorem of_average (P : Density T) {W : Weights} (m : MeasurableSet K)
    (s : ∀ z ∉ K, W.Γ z = 0)
    (h : ∀ R d : ℝ, 0 < R → 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (restricted P K p) ≤ C * cost p) : returnCondition W P := by
  intro R d β hr hd hb
  obtain ⟨C,c,e⟩ := h R d hr hd
  refine ⟨1,C*(1+β⁻¹),le_rfl,by positivity,?_⟩
  intro p hp hu
  rw [mul_assoc]
  exact (only_on P m s R d p).trans ((e p hp).trans
    (mul_le_mul_of_nonneg_left (absorb hp hu.le hb) c))

theorem returns (P : Density T) (ht : 0 ≤ T) (h : Two P K) (m : IsClosed K)
    {W : Weights} (s : ∀ z ∉ K, W.Γ z = 0) : returnCondition W P :=
  of_average P m.measurableSet s fun R _ _ hd => averaged P ht h m R hd

def Global (P : Density T) := ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b →
  ∀ z : PhasePoint, 2 ≤ rank (blockB P a b z)

lemma global_two (P : Density T) (g : Global P) : Two P univ := by
  intro a ha b hb ne z _
  rcases ne.lt_or_gt with l|l
  · rw [← rank_reverse P ha hb]
    exact g b hb a ha l _
  exact g a ha b hb l z

/-- Rank at least two on all launches suffices for all three weighted hypotheses. -/
theorem unit_global (P : Density T) (ht : 0 ≤ T) (g : Global P) :
    Hypotheses unitWeights P := by
  have := P.prob
  exact ⟨unit_mass _,unit_elastic _,returns P ht (global_two P g) isClosed_univ
    (fun _ h => False.elim (h (mem_univ _)))⟩

end
end CoulombR12.Secants
