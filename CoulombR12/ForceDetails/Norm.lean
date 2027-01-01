import CoulombR12.ForceDetails.Star

/-! The same sum of particlewise errors controls the signed vector and the absolute impulse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}

theorem triangles (p : IsPhysicalSystem B S ω s P) (rp : 0 < R) (l : J ⊆ Icc 0 s)
    (mj : MeasurableSet J) (i : Fin n) (U : Finset (Fin n)) (j : Fin n) :
    let g := actual P i U j
    let f := star P S ω i R j
    let D := error P S ω i U R J j
    D ≤ (∫ t in J, ‖g t‖) + (∫ t in J, ‖f t‖) ∧
    (∫ t in J, ‖g t‖) ≤ (∫ t in J, ‖f t‖) + D ∧
    ‖(∫ t in J, g t) - (∫ t in J, f t)‖ ≤ D := by
  intro g f D
  have x : IntegrableOn g J volume := actual_int p l
  have y : IntegrableOn f J volume := (star_int p rp l mj i j).1
  have d : IntegrableOn (fun t => g t - f t) J volume := x.sub y
  refine ⟨?_,?_,?_⟩
  · rw [← integral_add x.norm y.norm]
    exact integral_mono d.norm (x.norm.add y.norm) (fun t => norm_sub_le _ _)
  · change _ ≤ _ + ∫ t in J, ‖g t - f t‖
    rw [← integral_add y.norm d.norm]
    refine integral_mono x.norm (y.norm.add d.norm) (fun t => ?_)
    have e := norm_sub_norm_le (g t) (f t)
    change ‖g t‖ ≤ ‖f t‖ + ‖g t - f t‖
    linarith
  · rw [← integral_sub x y]
    exact norm_integral_le_integral_norm _

theorem starred_sum (p : IsPhysicalSystem B S ω s P) (rp : 0 < R) (l : J ⊆ Icc 0 s)
    (mj : MeasurableSet J) (i : Fin n) (H : Finset (Fin n)) :
    (∑ j ∈ H, ∫ t in J, ‖star P S ω i R j t‖) = (n:ℝ)⁻¹ *
      ∑ j ∈ H, probeSingularIntegral (P.x i) (P.v i) (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R J 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (star_int p rp l mj i j).2.1)

end
end CoulombR12.ForceDetails
