import CoulombR12.Hessian.Profile

/-! After a translation, the regularized part only sees the L¹ gap. -/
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

variable {p q : Point} (L : R3 →L[ℝ] G →L[ℝ] E)
  (h : CompactJet R C T g) (dp : 0 < δ) (hp : p ∈ zone T) (hq : q ∈ zone T)

def outer (δ : ℝ) (g : ℝ → PhasePoint → G) (p : Point) (u : R3) (z : PhasePoint) :=
  L (far δ (u+z.1)) (profile g p z)

def rest (δ : ℝ) (g : ℝ → PhasePoint → G) (p : Point) (u : R3) :=
  ∫ z, outer L δ g p u z

include dp in
lemma far_cont : Continuous (far δ) := by
  unfold far
  fun_prop (disch := intro x; positivity)

omit [FiniteDimensional ℝ E] in
include h dp hp in
lemma outer_int (u : R3) : Integrable (outer L δ g p u) := by
  have c : Continuous (outer L δ g p u) :=
    (L.continuous.comp ((far_cont dp).comp (continuous_const.add continuous_fst))).clm_apply
      (profile_cont h hp)
  apply c.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+‖p.2‖)) ?_
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  exact box h hp z (fun e => hz (by simp [outer,e]))

omit [FiniteDimensional ℝ E] in
include h dp hp hq in
lemma rest_diff (u : R3) :
    ‖(rest L δ g q u - rest L δ g p u) - (rest L δ g q 0 - rest L δ g p 0)‖ ≤
      (‖L‖*price δ*gap g q p)*‖u‖ := by
  have i (w : R3) : Integrable (fun z => outer L δ g q w z - outer L δ g p w z) := (outer_int L h dp hq w).sub (outer_int L h dp hp w)
  have j := (i u).sub (i 0)
  have b := ((profile_int h hq).sub (profile_int h hp)).norm.const_mul (‖L‖*(price δ*‖u‖))
  unfold rest
  rw [← integral_sub (outer_int L h dp hq u) (outer_int L h dp hp u),
    ← integral_sub (outer_int L h dp hq 0) (outer_int L h dp hp 0),← integral_sub (i u) (i 0)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono j.norm b ?_).trans_eq ?_)
  · intro z
    simp only [Pi.sub_apply,outer,zero_add,← map_sub]
    change ‖(L (far δ (u+z.1))-L (far δ z.1)) (profile g q z - profile g p z)‖ ≤ _
    rw [← map_sub]
    exact Jet.act ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (show ‖far δ (u+z.1)-far δ z.1‖ ≤ price δ*‖u‖ by
        simpa using far_lip dp (u+z.1) z.1) (norm_nonneg _))) le_rfl
  simp only [Pi.sub_apply,integral_const_mul,gap]; ring

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E] in
lemma rest_change (δ : ℝ) (g : ℝ → PhasePoint → G) (p : Point) (u : R3) :
    rest L δ g p u =
      ∫ z : PhasePoint, L (far δ z.1) (g p.1 (flipAt (p.2+u) z)) := by
  let : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  rw [← integral_add_left_eq_self ((u,0):PhasePoint)
    (f:=fun z => L (far δ z.1) (g p.1 (flipAt (p.2+u) z)))]
  unfold rest outer profile
  apply integral_congr_ae
  filter_upwards with z
  change L (far δ (u+z.1)) (g p.1 (p.2-z.1,z.2)) =
    L (far δ (u+z.1)) (g p.1 (p.2+u-(u+z.1),0+z.2))
  rw [show p.2+u-(u+z.1) = p.2-z.1 by abel,zero_add]

end
end CoulombR12.Hessian
