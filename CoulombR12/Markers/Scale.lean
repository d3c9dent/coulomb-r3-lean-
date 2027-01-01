import CoulombR12.Markers.Law

/-! Dilation conjugates Euclidean isometries and preserves trivial marginal symmetry. -/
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

open CoulombR3.Section4.Units (phase phase_apply density density_law)

def dilation (a : ℝ) (x : R3) := a • x
lemma measurable (a : ℝ) : Measurable (dilation a) :=
  (show Continuous (dilation a) by unfold dilation; fun_prop).measurable

def conjugate (ap : 0 < a) (U : R3 ≃ᵢ R3) : R3 ≃ᵢ R3 where
  toFun x := a⁻¹ • U (a • x)
  invFun x := a⁻¹ • U.symm (a • x)
  left_inv := by intro x; simp [smul_inv_smul₀ ap.ne',inv_smul_smul₀ ap.ne']
  right_inv := by intro x; simp [smul_inv_smul₀ ap.ne',inv_smul_smul₀ ap.ne']
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (a⁻¹ • U (a • x)) (a⁻¹ • U (a • y)) = dist x y
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,U.dist_eq,dist_eq_norm,← smul_sub,
      norm_smul,Real.norm_of_nonneg ap.le,Real.norm_of_nonneg (inv_pos.mpr ap).le,
      inv_mul_cancel_left₀ ap.ne',dist_eq_norm]

lemma Trivial.dilate {μ : Measure R3} (h : Trivial μ) (ap : 0 < a) :
    Trivial (Measure.map (dilation a) μ) := by
  intro U e y
  have i : Measure.map (conjugate ap U) μ = μ := by
    have j : (conjugate ap U : R3 → R3) = (dilation a⁻¹) ∘ U ∘ (dilation a) :=
      show (conjugate ap U : R3 → R3) = _ from rfl
    rw [j,← Measure.map_map (measurable _) (U.continuous.measurable.comp (measurable _)),
      ← Measure.map_map U.continuous.measurable (measurable _),e,
      Measure.map_map (measurable _) (measurable _)]
    have u : dilation a⁻¹ ∘ dilation a = id := funext fun x => inv_smul_smul₀ ap.ne' x
    rw [u,Measure.map_id]
  have q := h _ i (a⁻¹ • y)
  change a⁻¹ • U (a • a⁻¹ • y) = a⁻¹ • y at q
  rw [smul_inv_smul₀ ap.ne'] at q
  exact smul_right_injective R3 (inv_ne_zero ap.ne') q

theorem Asymmetric.scale (h : Asymmetric p) (c : Measurable p) (bp : 0 < b) :
    Asymmetric (density b p) := by
  have q := density_law bp c
  unfold Asymmetric
  rw [← q.map_eq,Measure.map_map measurable_fst q.measurable,
    Measure.map_map measurable_snd q.measurable]
  have u := h.1.dilate (show 0 < (b^2)⁻¹ by positivity)
  have v := h.2.dilate bp
  rw [Measure.map_map (measurable _) measurable_fst] at u
  rw [Measure.map_map (measurable _) measurable_snd] at v
  exact ⟨u,v⟩

end
end CoulombR12.Markers
