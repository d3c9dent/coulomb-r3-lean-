import CoulombR12.Markers.Mixture

/-! Arbitrarily small smooth asymmetric perturbations in a fixed compact set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

open Dependence (Near Supported)

lemma finite (I J : Initial) : ∃ C > 0, Near I.p J.p C := by
  let f := J.p - I.p
  have k : HasCompactSupport f := J.compact.sub I.compact
  have d : ContDiff ℝ ∞ f := J.smooth.sub I.smooth
  obtain ⟨B,h⟩ := compact_bound k d.continuous
  obtain ⟨A,l⟩ := compact_bound (k.fderiv ℝ) (d.continuous_fderiv (by simp))
  let C := max 1 (max B A)
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),fun z => (h z).trans
    ((le_max_left ..).trans (le_max_right ..)),fun z w => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (d.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ => (l x).trans ((le_max_right ..).trans (le_max_right ..)))
    convex_univ (mem_univ w) (mem_univ z)

lemma small (I J : Initial) (dp : 0 < δ) :
    ∃ a : ℝ, ∃ ap : 0 < a, ∃ au : a ≤ 1, Near I.p (mix I J ap au).p δ := by
  obtain ⟨C,p,h⟩ := finite I J
  let a := min 1 (δ/C)
  have ap : 0 < a := lt_min zero_lt_one (div_pos dp p)
  have au : a ≤ 1 := min_le_left ..
  have m : a*C ≤ δ := (le_div_iff₀ p).mp (min_le_right ..)
  have e (z) : (mix I J ap au).p z - I.p z = a*(J.p z-I.p z) := by
    change (1-a)*I.p z+a*J.p z-I.p z = _
    ring
  refine ⟨a,ap,au,?_⟩
  constructor
  · intro z
    rw [e,norm_mul,Real.norm_of_nonneg ap.le]
    exact (mul_le_mul_of_nonneg_left (h.value z) ap.le).trans m
  intro z w
  rw [e,e,← mul_sub,norm_mul,Real.norm_of_nonneg ap.le]
  exact (mul_le_mul_of_nonneg_left (h.lip z w) ap.le).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right m (norm_nonneg _))

theorem perturb (I : Initial) :
    ∃ R : ℝ, ∀ δ > 0, ∃ J : Initial, Supported J.p R ∧ Near I.p J.p δ ∧ Asymmetric J.p := by
  let D := Warm.ofInitial I
  have rp := Angular.radius_pos D
  have u : Supported I.p (Angular.radius D) := fun _ e => Angular.initial D e
  refine ⟨81*Angular.radius D,fun δ dp => ?_⟩
  obtain ⟨a,p,q,e⟩ := small I (auxiliary rp) dp
  have h := mixture rp u (shape rp) p q
  exact ⟨mix I (auxiliary rp) p q,h.supported rp,e,h.asymmetric rp (mix I (auxiliary rp) p q).smooth.continuous⟩

end
end CoulombR12.Markers
