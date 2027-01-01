import CoulombR12.Radial.Mass

/-! Exterior law and bounds on the mass profile. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Radial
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
open Isometries (Invariant)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
open CoulombR3.Section4.InitialWindow (Sphere₂ surface surface_mass unit_norm)
attribute [local irreducible] Density.J
variable {I : Initial}
set_option synthInstance.maxSize 8192

/-- An upper bound on the occupied spatial projection. -/
def Inside (f : PhasePoint → ℝ) (R : ℝ) := ∀ z, f z ≠ 0 → ‖z.1‖ ≤ R

lemma outside (g : Inside (P.f t) R) (le : R < ‖x‖) : rho (P.f t) x = 0 := by
  have e : (fun v : R3 => P.f t (x,v)) = fun _ => (0:ℝ) :=
    funext fun v => by_contra fun n => le.not_ge (g (x,v) n)
  unfold rho
  rw [e,integral_zero]

lemma total (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) :
    4 * Real.pi * (∫ s in Ioi (0:ℝ), s^2 * source P t s) = 1 := by
  have e (θ : Sphere₂) (r : ℝ) : rho (P.f t) (r • (θ:R3)) = source P t r :=
    Isometries.radial h (by simp [norm_smul])
  have a := Window.rho_mass P ht
  rw [Gauss.polar (Window.rho_integrable P ht)] at a
  simp_rw [e] at a
  rw [integral_const,surface_mass,smul_eq_mul] at a
  exact a

lemma full (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rn : 0 ≤ r)
    (g : Inside (P.f t) r) : mass P t r = 1 := by
  rw [enclosed ht h rn,intervalIntegral.integral_of_le rn,← total ht h]
  congr 1
  have e : Iic r ∩ Ioi (0:ℝ) = Ioc 0 r := by ext; simp [and_comm]
  rw [← e,← Measure.restrict_restrict measurableSet_Iic,← integral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  by_cases u : s ≤ r
  · exact indicator_of_mem (mem_Iic.mpr u) _
  rw [indicator_of_notMem (show s ∉ Iic r from u)]
  change 0 = s^2 * rho (P.f t) (s • axis 0)
  rw [outside g (by rw [radius (le_of_lt hs)]; exact lt_of_not_ge u),mul_zero]

lemma increases (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (an : 0 ≤ a) (e : a ≤ b) :
    mass P t a ≤ mass P t b := by
  rw [enclosed ht h an,enclosed ht h (an.trans e)]
  have u := source_cont P ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (u.intervalIntegrable 0 a) (u.intervalIntegrable a b)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg e fun s _ =>
    mul_nonneg (sq_nonneg s) (Window.rho_nn P ht _))

lemma unit (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rn : 0 ≤ r) :
    mass P t r ∈ Icc 0 1 := by
  have k := increases ht h le_rfl rn
  let R := max r P.c₀
  have i : Inside (P.f t) R := fun z hz => (le_add_of_nonneg_right (norm_nonneg z.2)).trans
    ((P.support t ht z hz).trans (le_max_right _ _))
  refine ⟨by simpa [mass] using k,?_⟩
  exact (increases ht h rn (le_max_left r P.c₀)).trans_eq (full ht h (rn.trans (le_max_left _ _)) i)

end
end CoulombR12.Radial
