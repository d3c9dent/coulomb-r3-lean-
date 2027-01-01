import CoulombR12.Exceptional.Alignment
import CoulombR12.Exceptional.Discount

/-! The spatial blocks of the actual flow, their right inverse, and a
uniform quadratic Taylor remainder in the phase variables. -/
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
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move

def dFlow (P : Density T) (a t : ℝ) (z : PhasePoint) :=
  fderiv ℝ (P.move a t) z
def dPos (P : Density T) (a t : ℝ) (z : PhasePoint) :=
  (ContinuousLinearMap.fst ℝ R3 R3).comp (dFlow P a t z)
def blockA (P : Density T) (a t : ℝ) (z : PhasePoint) :=
  (dPos P a t z).comp (ContinuousLinearMap.inl ℝ R3 R3)
def blockB (P : Density T) (a t : ℝ) (z : PhasePoint) :=
  (dPos P a t z).comp (ContinuousLinearMap.inr ℝ R3 R3)
def Taylor (P : Density T) :=
  P.M*T*Real.exp (3*max 1 P.M*T)

lemma Taylor_nn (P : Density T) (h : 0 ≤ T) : 0 ≤ Taylor P :=
  mul_nonneg (mul_nonneg P.m_nonneg h) (Real.exp_pos _).le

lemma dFlow_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    HasFDerivAt (P.move a t) (dFlow P a t z) z := by
  obtain ⟨V,_,_,d,_⟩ := (Window.canonical P).flow_variational ha (g:=fun _ => 0)
    integrableOn_zero z
  unfold dFlow
  rw [show P.move a t = fun y => (Window.trajectories P ha).atPhase y t from
    funext (P.move_eq ha ht)]
  exact (d _ ht).differentiableAt.hasFDerivAt

lemma dFlow_taylor (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z h : PhasePoint) :
    ‖P.move a t (z+h) - P.move a t z - dFlow P a t z h‖ ≤ Taylor P * ‖h‖^2 := by
  obtain ⟨V,_,_,d,m⟩ := (Window.canonical P).flow_variational ha (g:=fun _ => 0)
    integrableOn_zero z
  have hd : HasFDerivAt (P.move a t) (V t) z := by
    rw [show P.move a t = fun y => (Window.trajectories P ha).atPhase y t from
      funext (P.move_eq ha ht)]
    exact d t ht
  rw [dFlow,hd.fderiv,P.move_eq ha ht,P.move_eq ha ht]
  have y := m t ht h
  rw [sub_zero] at y
  exact y

lemma dFlow_bound (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z h : PhasePoint) :
    ‖dFlow P a t z h‖ ≤ growth P * ‖h‖ :=
  (dFlow P a t z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ (x₀:=z)
    (P.move_lipschitz ha ht)) h

lemma dFlow_inv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z h : PhasePoint) :
    dFlow P a t z (dFlow P t a (P.move a t z) h) = h := by
  have i := (dFlow_deriv P ha ht (P.move t a (P.move a t z))).comp (P.move a t z)
    (dFlow_deriv P ht ha _)
  rw [show P.move a t ∘ P.move t a = id from funext (P.inverse_move ht ha),
    P.inverse_move ha ht z] at i
  exact DFunLike.congr_fun (i.unique (hasFDerivAt_id _)) h

lemma split_pos (P : Density T) (a t : ℝ) (z h : PhasePoint) :
    blockA P a t z h.1 + blockB P a t z h.2 = dPos P a t z h := by
  change dPos P a t z (h.1,0) + dPos P a t z (0,h.2) = _
  rw [←map_add]
  simp

theorem inverse_blocks (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint)
    (h : growth P ≤ L) : ∃ Q, SplitDerivative (blockA P a t z) (blockB P a t z) Q L := by
  let Q := (dFlow P t a (P.move a t z)).comp (ContinuousLinearMap.inl ℝ R3 R3)
  refine ⟨Q,(growth_pos P).le.trans h,?_,?_⟩
  · intro e
    refine (dFlow_bound P ht ha _ (e,0)).trans ?_
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg e)] using
      (mul_le_mul_of_nonneg_right h (norm_nonneg e) : growth P*‖e‖ ≤ L*‖e‖)
  intro e
  rw [split_pos]
  exact congrArg Prod.fst (dFlow_inv P ha ht z (e,0))

lemma blockA_bound (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) (w : R3) :
    ‖blockA P a t z w‖ ≤ growth P * ‖w‖ := by
  exact ((norm_fst_le _).trans (dFlow_bound P ha ht z (w,0))).trans_eq (by simp [Prod.norm_def])

lemma blockB_bound (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) (w : R3) :
    ‖blockB P a t z w‖ ≤ growth P * ‖w‖ := by
  exact ((norm_fst_le _).trans (dFlow_bound P ha ht z (0,w))).trans_eq (by simp [Prod.norm_def])

lemma blockB_eq (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x v : R3) :
    blockB P a t (x,v) = velocityBlock P 0 a t x v := by
  have h : HasFDerivAt (fun u : R3 => (x,u)) (ContinuousLinearMap.inr ℝ R3 R3) v :=
    (hasFDerivAt_const (𝕜:=ℝ) x v).prodMk (hasFDerivAt_id v)
  have y := (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp v
    ((dFlow_deriv P ha ht (x,v)).comp v h)
  have e := velocityBlock_deriv P 0 ha ht x v
  rw [Force.zero_go] at e
  exact y.unique e

end Exceptional
end
end CoulombR12
