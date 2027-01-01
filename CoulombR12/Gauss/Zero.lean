import CoulombR12.Gauss.Small

/-! A field gradient minimizing the directional form in every direction is zero. -/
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

attribute [local irreducible] Density.J Directional.m

theorem zero (P : Density T) (ht : t ∈ Icc 0 T) (x : R3)
    (h : ∀ w, form (P.J t x) w ≤ 0) : P.J t x = 0 := by
  let A := P.J t x
  have f : ∀ i ∈ (Finset.univ : Finset (Fin 3)), form A (axis i) ≤ 0 :=
    fun _ _ => h _
  have k : trace A = 0 :=
    le_antisymm (Finset.sum_nonpos f) (trace_nn P ht x)
  have d (i : Fin 3) : ⟪axis i,A (axis i)⟫ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos f).mp k i (Finset.mem_univ _)
  have e (i j : Fin 3) : ⟪axis i,A (axis j)⟫ = 0 := by
    have s : ⟪axis j,A (axis i)⟫ = ⟪axis i,A (axis j)⟫ :=
      (real_inner_comm _ _).trans (P.sym _ ht _ _ _)
    have m : form A (axis i+axis j) ≤ 0 := h _
    have n : form A (axis i-axis j) ≤ 0 := h _
    simp only [form,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,d,s] at m n
    linarith
  have z (j : Fin 3) : A (axis j) = 0 := by
    ext i
    simpa only [axis,EuclideanSpace.basisFun_inner,PiLp.zero_apply] using e i j
  change A = 0
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [← basis_expansion v,map_sum]
  simp only [map_smul,z,smul_zero,Finset.sum_const_zero]
  rfl

theorem minimal (P : Density T) (ht : t ∈ Icc 0 T) (x : R3)
    (h : ∀ w, Directional.m P t w = form (P.J t x) w) : P.J t x = 0 :=
  zero P ht x (fun w => (h w).symm.trans_le (nonpos P ht w))

end
end CoulombR12.Gauss
