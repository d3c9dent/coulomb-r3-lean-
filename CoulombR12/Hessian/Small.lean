import CoulombR12.Hessian.Kernel

/-! Uniform L¹ control of the part removed by the regularization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hessian
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T s t r δ : ℝ} {x y : R3} {g : ℝ → PhasePoint → G}
  {P : Density T}

def core (R r : ℝ) (z : PhasePoint) : ℝ := {w : PhasePoint | ‖w.1‖ < r}.indicator (nearK R) z
def weight (R r : ℝ) := ∫ z, core R r z

lemma near_nn (R : ℝ) (z : PhasePoint) : 0 ≤ nearK R z :=
  mul_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma core_nn (R r : ℝ) (z : PhasePoint) : 0 ≤ core R r z :=
  indicator_nonneg (fun w _ => near_nn R w) _

lemma core_int (R r : ℝ) : Integrable (core R r) :=
  (near_int R).indicator (measurableSet_lt measurable_fst.norm measurable_const)

lemma weight_nn (R r : ℝ) : 0 ≤ weight R r := integral_nonneg (core_nn R r)

lemma small (R : ℝ) : Tendsto (weight R) (𝓝[>] 0) (𝓝 0) := by
  have h (z : PhasePoint) : Tendsto (fun r => core R r z) (𝓝[>] 0) (𝓝 0) := by
    by_cases e : z.1 = 0
    · simp [core,nearK,e,coulombK,indicator]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr e))]
      with r hr
    exact (indicator_of_notMem (show z ∉ {w : PhasePoint | ‖w.1‖ < r} from
      not_lt_of_ge (le_of_lt hr)) _).symm
  have a := tendsto_integral_filter_of_dominated_convergence (nearK R)
    (Eventually.of_forall fun r => (core_int R r).1)
    (Eventually.of_forall fun r => Eventually.of_forall fun z => show ‖core R r z‖ ≤ nearK R z by
      rw [Real.norm_of_nonneg (core_nn ..)]
      exact indicator_le_self' (fun x _ => near_nn R x) z)
    (near_int R) (Eventually.of_forall h)
  unfold weight
  simpa only [integral_zero] using a

theorem near_bound (p : 0 < δ) (q : δ ≤ 1) (z : PhasePoint) (hz : ‖z.2‖ ≤ R) :
    ‖coulombK z.1 - far δ z.1‖ ≤ 2*core R δ z := by
  rcases lt_or_ge ‖z.1‖ δ with h|h
  · rw [core,indicator_of_mem (show z ∈ {w : PhasePoint | ‖w.1‖ < δ} from h),nearK,
      indicator_of_mem (mem_ball_zero_iff.mpr (h.trans_le q)),
      indicator_of_mem (mem_closedBall_zero_iff.mpr hz),mul_one,two_mul]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (far_bound p _))
  rw [far_eq h,sub_self,norm_zero]
  exact mul_nonneg (by norm_num) (core_nn ..)

end
end CoulombR12.Hessian
