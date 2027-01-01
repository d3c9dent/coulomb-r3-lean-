import CoulombR12.Exceptional.SmallU

/-! Two-column minors. Testing against the time column suffices after the
small relative-speed case is removed. -/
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

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {B B' X : R3 →L[ℝ] R3} {f : R3 →L[ℝ] ℝ} {j y j' y' w : R3}

def minor (f : R3 →L[ℝ] ℝ) (j : R3) : R3 →L[ℝ] R3 :=
  f j • ContinuousLinearMap.id ℝ R3 - f.smulRight j

@[simp] lemma minor_apply (f : R3 →L[ℝ] ℝ) (j y : R3) :
    minor f j y = f j • y - f y • j := rfl

lemma minor_self (f : R3 →L[ℝ] ℝ) (j : R3) : minor f j j = 0 := sub_self _

theorem minor_bound (hf : ‖f‖ ≤ 1) (j y : R3) :
    ‖minor f j y‖ ≤ 2*‖j‖*‖y‖ := by
  have e (x : R3) : ‖f x‖ ≤ ‖x‖ := (f.le_of_opNorm_le hf x).trans_eq (one_mul _)
  rw [minor_apply]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (e _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (e _) (norm_nonneg _))).trans_eq (by ring)

theorem minor_move (hf : ‖f‖ ≤ 1) (j y j' y' : R3) :
    ‖minor f j y‖ ≤ ‖minor f j' y'‖ + 2*dist j j'*‖y‖ + 2*‖j'‖*dist y y' := by
  have id : minor f j y = (minor f j' y' + minor f (j-j') y) + minor f j' (y-y') := by
    simp only [minor_apply,map_sub,sub_smul,smul_sub]
    abel
  rw [id,dist_eq_norm,dist_eq_norm]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add le_rfl (minor_bound hf _ _))) (minor_bound hf _ _))

theorem minor_small (e : f j = ‖j‖) (pj : δ ≤ ‖j‖) (fy : f y = 0) :
    δ * ‖y‖ ≤ ‖minor f j y‖ := by
  rw [minor_apply,fy,zero_smul,sub_zero,e,norm_smul,norm_norm]
  exact mul_le_mul_of_nonneg_right pj (norm_nonneg _)

def axis (i : Fin 3) : R3 := EuclideanSpace.basisFun (Fin 3) ℝ i

@[simp] lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i

lemma basis_expansion (w : R3) : (∑ i : Fin 3, w i • axis i) = w := by
  simpa only [EuclideanSpace.basisFun_repr,axis] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w

lemma extend_axis (B : R3 →L[ℝ] R3) (e : ∀ i, ‖B (axis i)‖ ≤ r) (w : R3) :
    ‖B w‖ ≤ 3*r*‖w‖ := by
  have a : B w = ∑ i : Fin 3, w i • B (axis i) := by
    conv_lhs => rw [← basis_expansion w,map_sum]
    simp only [map_smul]
  rw [a]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ => ‖w‖*r) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le w i) (e i) (norm_nonneg _) (norm_nonneg _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def Flat (B : R3 →L[ℝ] R3) (y j : R3) (r : ℝ) : Prop :=
  ∀ f : R3 →L[ℝ] ℝ, ‖f‖ ≤ 1 →
    (∀ i, ‖minor f j (B (axis i))‖ ≤ r) ∧ ‖minor f j y‖ ≤ r

lemma Flat.velocity (h : Flat B y j r) (hf : ‖f‖ ≤ 1) (w : R3) :
    ‖minor f j (B w)‖ ≤ 3*r*‖w‖ :=
  extend_axis ((minor f j).comp B) (h f hf).1 w

theorem Flat.thin (h : Flat B y j r) (pj : δ ≤ ‖j‖) (dp : 0 < δ) :
    Thin B (3*r/δ) := by
  obtain ⟨f,hf,e⟩ := exists_dual_vector'' ℝ j
  refine ⟨f.comp B,fun w hw => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ dp,mul_comm]
  exact (minor_small e pj hw).trans (h.velocity hf w)

theorem Flat.position (h : Flat B (X w - B v) j r) (hf : ‖f‖ ≤ 1) :
    ‖minor f j (X w)‖ ≤ r + 3*r*‖v‖ := by
  have e := (h f hf).2
  rw [map_sub] at e
  exact (norm_le_norm_sub_add _ (minor f j (B v))).trans (add_le_add e (h.velocity hf _))

end Exceptional
end
end CoulombR12
