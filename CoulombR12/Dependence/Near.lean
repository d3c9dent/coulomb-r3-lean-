import CoulombR12.Dependence.Integral
import CoulombR12.Dependence.Flow
import CoulombR12.Dependence.Source

/-! Transport of the uniform norm and derivative control by spatial Lipschitz bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

/-- Uniform norm and global Lipschitz seminorm of the difference. For
differentiable densities this controls the full first jet. -/
structure Near (f g : PhasePoint → ℝ) (δ : ℝ) : Prop where
  value : ∀ z, ‖g z-f z‖ ≤ δ
  lip : ∀ z w, ‖(g z-f z)-(g w-f w)‖ ≤ δ * ‖z-w‖

lemma Near.nonnegative {f g : PhasePoint → ℝ} (h : Near f g δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (h.value 0)

lemma Near.derivative (h : Near (P.f t) (Q.f t) δ) (ht : t ∈ Icc 0 T) (i : t ∈ Icc 0 S)
    (z : PhasePoint) : ‖Q.phaseD t z - P.phaseD t z‖ ≤ δ := by
  have l : LipschitzWith ⟨δ,h.nonnegative⟩ (fun w => Q.f t w - P.f t w) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact h.lip x y
  rw [← ((Q.phaseDeriv _ i z).sub (P.phaseDeriv _ ht z)).fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (x₀:=z) l

def cost (θ : ℝ → ℝ) (t : ℝ) := ∫ r in (0:ℝ)..t, θ r
def estimate (P : Density T) (δ e : ℝ) := (δ + 2*P.cf*e) * growth P

lemma norm_int (ht : 0 ≤ t) (c : Continuous θ) {f : ℝ → ℝ}
    (i : IntervalIntegrable f volume 0 t) (g : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ C*θ s) :
    ‖∫ s in (0:ℝ)..t, f s‖ ≤ C * cost θ t := by
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans
    ((intervalIntegral.integral_mono_on ht i.norm
      ((c.intervalIntegrable _ _).const_mul C) g).trans_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  rfl

lemma Prefix.value (q : Prefix P Q θ t) (c : Continuous θ) (h : Near (P.f 0) (Q.f 0) δ)
    (z : PhasePoint) : ‖Q.f t z-P.f t z‖ ≤ estimate P δ (cost θ t) := by
  have i := int P Q q.le q.time z
  have e : 0 ≤ cost θ t := intervalIntegral.integral_nonneg q.time.1 fun s hs =>
    (norm_nonneg _).trans ((q.close _ hs).value 0)
  rw [duhamel P Q q.le q.time]
  refine (norm_sub_le ..).trans ((add_le_add (h.value _) (norm_int q.time.1 c i (C:=P.cf)
    (fun s hs => (q.close s hs).bound (q.inside hs) _))).trans ?_)
  have j := P.hcf
  have d := h.nonnegative
  have m : δ + P.cf*cost θ t ≤ δ + 2*P.cf*cost θ t := by nlinarith
  exact m.trans (le_mul_of_one_le_right (by positivity)
    (growth_one P ((q.time.1.trans q.time.2).trans q.le)))

end
end CoulombR12.Dependence
