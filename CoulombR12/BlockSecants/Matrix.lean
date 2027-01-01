import CoulombR12.FlightDetails.Secant

/-! The continuous symmetric secant matrix has operator norm at most the same kernel used in the integral estimate. Set the zero block to the empty set exactly. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BlockSecants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {k m : ℕ} {X : TestGroup k} {Y : TestGroup m} {x y : R3}
  {i j : Fin k} {a b : Fin m} {A₀ L G E R s t p Q N T : ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def block (T N s : ℝ) (l : ℕ) := if l = 0 then (∅ : Set ℝ) else blockTrunc T N s l

@[simp] theorem block_zero (T N s : ℝ) : block T N s 0 = ∅ := by simp [block]

theorem zero_ae (T N s : ℝ) :
    block T N s 0 =ᵐ[volume] blockTrunc T N s 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ:=volume) (0:ℝ))] with t ht
  have ne : t ≠ 0 := ht
  simp [block,blockTrunc,blockSet,ne]

theorem matrix (np : 0 < N) (hx : x ≠ 0) (hy : y ≠ 0) :
    let k := secantKernel 2 N ‖x‖ ‖y‖
    let M := secantMat N x y
    N⁻¹ • (coulombK x - coulombK y) = M (x-y) ∧
    ‖coulombK x - coulombK y‖/N ≤ k*‖x-y‖ ∧
    ‖M‖ ≤ k ∧
    ContinuousAt (fun p : R3 × R3 => secantMat N p.1 p.2) (x,y) ∧
    secantMat N y x = M ∧ secantMat N (-x) (-y) = M ∧
    (x = y → M = N⁻¹ • fderiv ℝ coulombK x) := by
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  refine ⟨coulombK_sub_eq_secantMat np.ne' hx hy,?_,?_,
    FlightDetails.secant_cont _ np px py,secantMat_swap ..,secantMat_neg ..,?_⟩
  · have e := norm_coulombK_sub_le np hx hy
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr np).le,←div_eq_inv_mul] at e
  · exact ContinuousLinearMap.opNorm_le_bound _ (by unfold secantKernel; positivity)
      (norm_secantMat_apply_le np hx hy)
  · rintro rfl
    exact FlightDetails.diagonal N hx

end
end CoulombR12.BlockSecants
