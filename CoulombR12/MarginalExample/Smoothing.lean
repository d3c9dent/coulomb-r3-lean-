import CoulombR12.MarginalExample.Exact

/-! Uniform test control for arbitrary probability measures supported on balls of radius o(r). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

/-- The error bound is uniform in the entire shrinking ball, not just
at its center. Both positions and both velocities can move. -/
lemma pointwise (m : ‖e‖ = 1) (cp : 0 < c) :
    ∃ b > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) b, ∀ z ∈ closedBall (point e r) (r*b),
      |r^2 * H z - 1| < c := by
  let A : PhasePoint → R3 := Prod.snd
  let j := PairTest.profile (center e) A 1 0
  have q : ContinuousAt j (0,ray e) := PairTest.regular
    (by rw [PairTest.gap_ray];exact norm_pos_iff.mp (by rw [m];norm_num))
    zero_lt_one continuousAt_snd continuousAt_snd 0
  have t : j (0,ray e) = 1 := by
    simp only [j,PairTest.profile,PairTest.gap_ray,zero_mul,zero_div,div_one,sub_zero,
      shift,zero_smul,add_zero]
    change ⟪coulombK e,e-0⟫ = _
    rw [sub_zero,real_inner_comm,inner_coulombK_self,m,inv_one]
  obtain ⟨b,bp,k⟩ := Metric.continuousAt_iff.mp q c cp
  refine ⟨b/2,half_pos bp,?_⟩
  intro r hr y hy
  let z := r⁻¹ • (y-center e)
  have i : shift (center e) r z = y := by simp [shift,z,smul_inv_smul₀ hr.1.ne']
  have a₀ : dist z (ray e) < b := by
    have f : y - point e r = r • (z-ray e) := by
      rw [smul_sub,show r • z = y-center e from smul_inv_smul₀ hr.1.ne' _,point,shift]
      abel
    rw [dist_eq_norm]
    rw [mem_closedBall,dist_eq_norm,f,norm_smul,Real.norm_of_nonneg hr.1.le] at hy
    exact ((mul_le_mul_iff_right₀ hr.1).mp hy).trans_lt (half_lt_self bp)
  have p : dist (r,z) ((0:ℝ),ray e) < b := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact ⟨hr.2.trans (half_lt_self bp),a₀⟩
  have d := k p
  have m₀ : gap (center e) = 0 := sub_zero _
  rw [Real.dist_eq,t,show j (r,z) = _ from (PairTest.scaled m₀ hr.1 A 1 0 z).symm,i,
    PairTest.exponent,zero_div,sub_zero,div_one] at d
  exact d

def Supported (e : R3) (ν : ℝ → Measure Pair) :=
  ∀ b > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ᵐ z ∂ν r, z ∈ closedBall (point e r) (r*b)

lemma support {ν : ℝ → Measure Pair} {s : ℝ → ℝ}
    (h : Tendsto (fun r => s r/r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (l : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ z ∂ν r, z ∈ closedBall (point e r) (s r)) :
    Supported e ν := by
  intro b bp
  filter_upwards [l,h.eventually (gt_mem_nhds bp),self_mem_nhdsWithin] with r k u p
  have i : s r ≤ r*b := (div_le_iff₀' (show 0 < r from p)).mp (le_of_lt u)
  exact k.mono fun _ d => closedBall_subset_closedBall i d

end
end CoulombR12.MarginalExample
