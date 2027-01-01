import CoulombR12.Directional.Infimum

/-! Joint continuity and homogeneity of the directional minimum value. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

lemma form_smul (A : R3 →L[ℝ] R3) (w : R3) (r : ℝ) :
    form A (r • w) = r^2*form A w := by
  rw [form,form,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

lemma homogeneity (P : Density T) (ht : t ∈ Icc 0 T) (w : R3) (r : ℝ) :
    m P t (r • w) = r^2*m P t w := by
  by_cases k : r = 0
  · simp [k]
  apply le_antisymm
  · rw [← div_le_iff₀' (by positivity)]
    apply le_ciInf
    intro x
    rw [div_le_iff₀' (by positivity),← form_smul]
    exact at_pos P ht _ x
  apply le_ciInf
  intro x
  rw [form_smul]
  exact mul_le_mul_of_nonneg_left (at_pos P ht _ _) (sq_nonneg _)

lemma time (P : Density T) (w : R3) : ContinuousOn (fun t => m P t w) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε e
  have j : 0 < ‖w‖^2 + 1 := by positivity
  obtain ⟨δ,b,g⟩ := conv_uniform P.jetD (liftK scalarK) (div_pos e j)
  refine ⟨δ,b,?_⟩
  intro s hs a
  rw [Real.dist_eq]
  apply (perturb P P hs ht w (g s hs t ht a)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ j]
  linarith

theorem joint (P : Density T) :
    ContinuousOn (uncurry (m P)) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,w⟩ ⟨ht,_⟩
  let A := Icc (0:ℝ) T ×ˢ (univ : Set R3)
  let g (y : ℝ × R3) := P.M*(‖y.2‖+‖w‖)*‖y.2-w‖
  have cg : Continuous g := by unfold g; fun_prop
  have u : Tendsto g (𝓝[A] (t,w)) (𝓝 0) := by
    have h := (cg.tendsto (t,w)).mono_left (nhdsWithin_le_nhds (s:=A))
    simpa only [show g (t,w) = 0 by simp [g] ] using h
  have i : Tendsto (fun y : ℝ × R3 => m P y.1 y.2 - m P y.1 w) (𝓝[A] (t,w)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) _ u
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    exact vector P hy.1 y.2 w
  have k : ContinuousOn (fun y : ℝ × R3 => m P y.1 w) A :=
    (time P w).comp continuous_fst.continuousOn (fun _ h => h.1)
  have j := i.add (k (t,w) ⟨ht,trivial⟩).tendsto
  rw [zero_add] at j
  exact j.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

attribute [local irreducible] m in
theorem along (P : Density T) {X : Type*} [TopologicalSpace X] {A : Set X}
    {t : X → ℝ} {w : X → R3}
    (ct : ContinuousOn t A) (cw : ContinuousOn w A) (h : MapsTo t A (Icc 0 T)) :
    ContinuousOn (fun x => m P (t x) (w x)) A :=
  (joint P).comp (f:=fun x => (t x,w x)) (ct.prodMk cw) (fun _ i => ⟨h i,trivial⟩)

end
end CoulombR12.Directional
