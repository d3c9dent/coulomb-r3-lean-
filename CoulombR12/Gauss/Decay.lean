import CoulombR12.Gauss.Trace

/-! Exterior integral representation and uniform inverse-cube decay of the field derivative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Gauss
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
open CoulombR3.Section4.InitialWindow (rho Sphere₂ surface surface_mass unit_norm radial_norm)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.InitialWindow (kernel_derivative reflection_cap outsideBall)

def inside (P : Density T) (t R : ℝ) :=
  ∀ x, rho (P.f t) x ≠ 0 → ‖x‖ ≤ R

lemma localized (P : Density T) (ht : t ∈ Icc 0 T) : inside P t P.c₀ :=
  fun _ => Window.rho_supp P ht

lemma inside.zero (k : inside P t R) (h : R < ‖x‖) : rho (P.f t) x = 0 :=
  by_contra fun e => h.not_ge (k x e)

lemma inside.first (k : inside P t R) (h : R < ‖x‖) :
    fderiv ℝ (rho (P.f t)) x = 0 := by
  have g : rho (P.f t) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono (fun _ m => k.zero m)
  rw [g.fderiv_eq]
  simp

lemma distant (h : R+r < ‖x‖) (k : ‖y‖ ≤ r) : R < ‖x-y‖ := by
  have e := norm_sub_le_norm_sub_add_norm_sub x y 0
  simp only [sub_zero] at e
  linarith

lemma exterior (P : Density T) (ht : t ∈ Icc 0 T) (h : P.c₀+1 < ‖x‖) (u : R3) :
    P.J t x u = ∫ y in outsideBall, Window.far P t x u y := by
  have k := localized P ht
  have a : ∫ y in ball (0:R3) 1, Window.dconv P t x u y = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [Window.dconv,k.first (distant h (mem_ball_zero_iff.mp hy).le)]
    simp
  have b : Window.boundary P t x u = 0 := by
    have d (θ : Sphere₂) : Window.conv P t x θ = 0 := by
      rw [Window.conv,k.zero (distant h (unit_norm θ).le),zero_smul]
    simp [Window.boundary,d]
  obtain ⟨i,e⟩ := Window.spatial_jacobian P ht x u
  rw [e,Window.split_integral i,Window.boundary_term P ht x u,a,b,zero_add,zero_add]

theorem decay (P : Density T) (ht : t ∈ Icc 0 T) (r1 : 1 ≤ r)
    (h : P.c₀+r < ‖x‖) : ‖P.J t x‖ ≤ 2*(r^3)⁻¹ := by
  have rp := zero_lt_one.trans_le r1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [exterior P ht (by linarith)]
  apply Window.outer_estimate (P:=P) ht (by positivity) x
  intro y _
  by_cases e : rho (P.f t) (x-y) = 0
  · simp [Window.far,e]
  have a : r < ‖y‖ := by
    by_contra! w
    exact (distant h w).not_ge (Window.rho_supp P ht e)
  have b := norm_pos_iff.mp (rp.trans a)
  rw [Window.far,norm_smul,Real.norm_of_nonneg (Window.rho_nn P ht _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Window.rho_nn P ht _)
  rw [kernel_derivative b,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ rp.le a.le 3))
    (reflection_cap b u) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end CoulombR12.Gauss
