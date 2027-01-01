import CoulombR12.Hessian.Near

/-! The field Hessian is jointly continuous for C¹,¹ data, including the endpoints. -/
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

def jac (p : Point) (g : ℝ → PhasePoint → G) :=
  convK (liftK L) (fun t => fderiv ℝ (g t)) p.1 p.2

include h
variable (l : ∀ t ∈ Icc 0 T, ∀ z w, ‖g t z - g t w‖ ≤ C*‖z-w‖)
include l

lemma shifted (h₀ : p ∈ zone T) :
    HasFDerivAt (fun u => convK L g p.1 (p.2+u)) (jac L p g) 0 := by
  have a := (hasFDerivAt_id (𝕜:=ℝ) (0:R3)).const_add p.2
  have b := convolution_hasFDerivAt h L h₀.1 (l _ h₀.1) (p.2+0)
  simpa only [Function.comp_def,id_eq,add_zero,ContinuousLinearMap.comp_id,jac] using b.comp 0 a

include dp hp hq in
lemma estimate (du : δ ≤ 1) :
    ‖jac L q g-jac L p g‖ ≤
      4*‖L‖*C*weight R δ + ‖L‖*price δ*gap g q p := by
  apply ((shifted L h l hq).sub (shifted L h l hp)).le_of_lip'
  · unfold price
    positivity [h.pos,weight_nn R δ,gap_nn g q p]
  apply Eventually.of_forall
  intro u
  have a := inner_diff L h dp hq du l u
  have b := inner_diff L h dp hp du l u
  have c := rest_diff L h dp hp hq u
  let A (w : Point) (x : R3) := convK L g w.1 (w.2+x)-rest L δ g w x
  let M := 2*‖L‖*C*weight R δ*‖u‖
  have t : ‖(A q u-A q 0)-(A p u-A p 0)‖ ≤ M+M :=
    (norm_sub_le ..).trans (add_le_add a b)
  rw [sub_zero]
  refine le_trans ?_ (show M+M+‖L‖*price δ*gap g q p*‖u‖ ≤ _ by unfold M; exact le_of_eq (by ring))
  apply le_trans _ (add_le_add t c)
  apply le_trans _ (norm_add_le ..)
  exact le_of_eq (congrArg norm (by simp only [Pi.sub_apply,A];abel))

theorem joint : ContinuousOn (fun p => jac L p g) (zone T) := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have w : Tendsto (fun δ => 4*‖L‖*C*weight R δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (small R).const_mul (4*‖L‖*C)
  have d : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds one_pos)] with r a b using ⟨a,b⟩
  obtain ⟨δ,⟨dp,du⟩,e⟩ := (d.and (w.eventually (gt_mem_nhds (half_pos ep)))).exists
  have v : Tendsto (fun q => ‖L‖*price δ*gap g q p) (𝓝[zone T] p) (𝓝 0) := by
    simpa only [mul_zero] using (gap_small h hp).const_mul (‖L‖*price δ)
  filter_upwards [self_mem_nhdsWithin,v.eventually (gt_mem_nhds (half_pos ep))] with q hq f
  rw [dist_eq_norm]
  exact (estimate L h dp hp hq l du.le).trans_lt (by linarith)

omit h l in
theorem _root_.CoulombR12.Density.hessian_continuous (P : Density T) :
    ContinuousOn (uncurry P.Hess) (Icc 0 T ×ˢ univ) :=
  joint (liftK scalarK) P.jetD P.phaseLip

end
end CoulombR12.Hessian
