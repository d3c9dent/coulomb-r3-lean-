import CoulombR12.Gauss.Ray

/-! Poisson trace formula for the actual Jacobian of the classical density. -/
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

def trace (A : R3 →L[ℝ] R3) := ∑ i : Fin 3, form A (axis i)

lemma expand (P : Density T) (t : ℝ) (x y : R3) :
    kernel P t x y = ∑ i : Fin 3, ⟪axis i,Window.dconv P t x (axis i) y⟫ := by
  let L := fderiv ℝ (rho (P.f t)) (x-y)
  have g := congrArg L (basis_expansion (coulombK y)).symm
  rw [map_sum] at g
  refine g.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,Window.dconv,real_inner_smul_right,
    axis,EuclideanSpace.basisFun_inner]
  exact mul_comm _ _

lemma integrate (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (kernel P t x) ∧ trace (P.J t x) = ∫ y, kernel P t x y := by
  let g (i : Fin 3) (y : R3) := ⟪axis i,Window.dconv P t x (axis i) y⟫
  have j (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : Integrable (g i) :=
    (Window.spatial_jacobian P ht x (axis i)).1.const_inner (𝕜:=ℝ) _
  have e : kernel P t x = fun y => ∑ i, g i y := funext (expand P t x)
  rw [e,integral_finsetSum _ j]
  refine ⟨integrable_finsetSum _ j,Finset.sum_congr rfl fun i _ => ?_⟩
  obtain ⟨u,v⟩ := Window.spatial_jacobian P ht x (axis i)
  rw [form,v,← integral_inner u]

/-- Poisson's equation with the normalization of the manuscript. -/
theorem poisson (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    trace (P.J t x) = 4*Real.pi*rho (P.f t) x := by
  obtain ⟨i,h⟩ := integrate P ht x
  rw [h,polar i]
  simp_rw [ray P ht x]
  rw [integral_const,surface_mass,smul_eq_mul]

lemma trace_nn (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    0 ≤ trace (P.J t x) := by
  rw [poisson P ht]
  exact mul_nonneg (by positivity) (Window.rho_nn P ht x)

end
end CoulombR12.Gauss
