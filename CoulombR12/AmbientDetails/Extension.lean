import CoulombR12.AmbientDetails.Jacobian

/-! At each phase and date a full differentiable extension at that point exists. All differentiable extensions give the same matrix, even at a boundary return. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.AmbientDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Shooting
open ElasticRank (Input Data)
variable {a b T : ℝ} {P : Density T} {Q : Tower.First T} {x u u' : R3} {y : Data}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

theorem ambient (e : P.f = Q.f) (tp : 0 < T) (ha : a ∈ Icc 0 T) (hy : y.2 ∈ Icc 0 T) :
    (∃ G : Data → R3, EqOn G (F Q a) (univ ×ˢ Icc 0 T) ∧ HasFDerivAt G (J Q a y) y) ∧
    (∀ G : Data → R3, EqOn G (F Q a) (univ ×ˢ Icc 0 T) →
      DifferentiableAt ℝ G y → fderiv ℝ G y = J Q a y) := by
  let U : Set Data := univ ×ˢ Icc 0 T
  have m : y ∈ U := ⟨mem_univ _,hy⟩
  constructor
  · let L := J Q a y
    let G := fun z => if z ∈ U then F Q a z else F Q a y + (L z-L y)
    have eq : EqOn G (F Q a) U := fun z h => ite_eq_left h
    refine ⟨G,eq,?_⟩
    have a₁ : HasFDerivWithinAt G L U y := by
      apply HasFDerivWithinAt.congr _ eq (eq m)
      unfold L
      rw [matrix e tp ha hy]
      exact joint e ha hy
    have aff : HasFDerivAt (fun z => F Q a y + (L z-L y)) L y :=
      (L.hasFDerivAt.sub_const (L y)).const_add _
    have a₂ : HasFDerivWithinAt G L Uᶜ y := aff.hasFDerivWithinAt.congr
      (fun z h => ite_eq_right h) (by simp only [eq m,sub_self,add_zero])
    exact (a₁.union a₂).hasFDerivAt (by rw [union_compl_self];exact univ_mem)
  intro G eq d
  have b : HasFDerivWithinAt (F Q a) (fderiv ℝ G y) U y :=
    d.hasFDerivAt.hasFDerivWithinAt.congr eq.symm (eq m).symm
  exact (b.fderivWithin (unique tp hy)).symm

end
end CoulombR12.AmbientDetails
