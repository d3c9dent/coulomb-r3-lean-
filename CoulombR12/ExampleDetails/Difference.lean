import CoulombR12.Dependence.Path

/-! The linear inhomogeneous equation for the difference of two solutions, before integration along a competing characteristic. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

def diff (P Q : Density T) (t : ℝ) (z : PhasePoint) := Q.f t z - P.f t z

theorem field (P Q : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    selfField (diff P Q) t x = selfField Q.f t x - selfField P.f t x := by
  unfold selfField diff
  simp_rw [sub_smul]
  exact integral_sub (Q.poisson_int ht x) (P.poisson_int ht x)

/-- The sign and the choice of which field transports the difference
are fixed by the equations of the two classical solutions. -/
theorem equation (P Q : Density T) (ht : t ∈ Ioo 0 T) (z : PhasePoint) :
    HasFDerivAt (uncurry (diff P Q)) (Q.df t z - P.df t z) (t,z) ∧
    fderiv ℝ (uncurry (diff P Q)) (t,z) (1,z.2,selfField Q.f t z.1) =
      -P.phaseD t z (0,selfField (diff P Q) t z.1) := by
  have h : HasFDerivAt (uncurry (diff P Q)) (Q.df t z - P.df t z) (t,z) :=
    (Q.derivative t ht z).sub (P.derivative t ht z)
  refine ⟨h,?_⟩
  rw [h.fderiv]
  change Q.df t z (1,z.2,selfField Q.f t z.1) - P.df t z (1,z.2,selfField Q.f t z.1) = _
  rw [Q.vlasov _ ht,zero_sub,Dependence.equation P Q ht,
    field P Q (Ioo_subset_Icc_self ht)]
  rfl

end
end CoulombR12.ExampleDetails
