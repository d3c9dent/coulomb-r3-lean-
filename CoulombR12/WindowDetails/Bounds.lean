import CoulombR12.WindowDetails.Radial

/-! From the physical density to the exact supremum bound for the electric field. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section4.InitialWindow (rho outsideBall surface_mass unit_norm)
open CoulombR3.Section2.Particles CoulombR3.Section2.Background Picard
open CoulombR12.Window
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
variable {n : ℕ} {T t r ε : ℝ} {I : Datum} {P : Density T}

/-- The intermediate supremum norms in the bootstrap. -/
def densityHeight (P : Density T) (t : ℝ) := ⨆ x, ‖rho (P.f t) x‖
def derivativeHeight (P : Density T) (t : ℝ) := ⨆ x, ‖fderiv ℝ (rho (P.f t)) x‖

theorem pointwise (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x : R3) :
    ‖rho (P.f t) x‖ ≤ densityHeight P t ∧
      ‖fderiv ℝ (rho (P.f t)) x‖ ≤ derivativeHeight P t :=
  ⟨le_ciSup (f:=fun y => ‖rho (P.f t) y‖) ⟨_,forall_mem_range.mpr (rho_high ht h v)⟩ x,
    le_ciSup (f:=fun y => ‖fderiv ℝ (rho (P.f t)) y‖) ⟨_,forall_mem_range.mpr (rho_grad ht v)⟩ x⟩

theorem caps (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) :
    0 ≤ densityHeight P t ∧ densityHeight P t ≤ vol I*height I ∧
    0 ≤ derivativeHeight P t ∧ derivativeHeight P t ≤ 2*vol I*grad I :=
  ⟨(norm_nonneg _).trans (pointwise ht h v 0).1,ciSup_le (rho_high ht h v),
    (norm_nonneg _).trans (pointwise ht h v 0).2,ciSup_le (rho_grad ht v)⟩

theorem field (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) :
    (⨆ x, ‖selfField P.f t x‖) ≤ 4*Real.pi*densityHeight P t+1 ∧
      4*Real.pi*densityHeight P t+1 ≤ force I := by
  obtain ⟨_,l,_⟩ := caps ht h v
  constructor
  · refine ciSup_le fun x => ?_
    obtain ⟨i,e⟩ := spatial_field P ht x
    rw [e,split_integral i]
    have j : ∀ y, ‖conv P t x y‖ ≤ densityHeight P t*‖coulombK y‖ := by
      intro y
      rw [conv,norm_smul]
      exact mul_le_mul_of_nonneg_right (pointwise ht h v _).1 (norm_nonneg _)
    have m : ∀ y ∈ outsideBall, ‖conv P t x y‖ ≤ 1*rho (P.f t) (x-y) := by
      intro y hy
      have r := rho_nn P ht (x-y)
      rw [conv,norm_smul,Real.norm_of_nonneg r,norm_coulombK,one_mul]
      exact mul_le_of_le_one_right r (inv_le_one_of_one_le₀ (one_le_pow₀ hy.out.le))
    refine (norm_add_le ..).trans ((add_le_add (inner_estimate j)
      (outer_estimate ht zero_le_one x m)).trans_eq ?_)
    ring
  unfold force
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 4*Real.pi)]

end
end CoulombR12.WindowDetails
