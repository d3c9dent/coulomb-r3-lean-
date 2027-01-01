import CoulombR12.ForceDetails.Norm

/-! Use precisely one L¹ comparison, once for the impulse and once for the difference of the two primitives. -/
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

theorem remainder (p : IsPhysicalSystem B S ω s P)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) (i : Fin n) (U : Finset (Fin n)) :
    bulkRemainderIntegral B P i U b - bulkRemainderIntegral B P i U a =
      (∑ j, ∫ t in Icc a b, actual P i U j t) - ∫ t in Icc a b, B.E t (P.x i t) := by
  have l : Icc a b ⊆ Icc 0 s := Icc_subset_Icc ha bs
  have e : IntegrableOn (fun t => B.E t (P.x i t)) (Icc a b) volume :=
    ((continuousOn_bulkE p i).mono l).integrableOn_Icc
  have f : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (actual P i U j) (volume.restrict (Icc a b)) := fun _ _ => actual_int p l
  rw [bulkRemainderIntegral_sub_eq p i U ha ab bs,intervalIntegral.integral_of_le ab,
    setIntegral_congr_set Ioc_ae_eq_Icc,←integral_finsetSum _ f,←integral_sub (integrable_finsetSum _ f) e]
  simp only [bulkRemainderIntegrand,Finset.sum_filter,actual]

theorem both (p : IsPhysicalSystem B S ω s P) (rp : 0 < R)
    (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s)
    (win : probeWindowBounds B (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b C)
    (len : b-a ≤ probeH n) (U : Finset (Fin n)) :
    let D := ∑ j, error P S ω i U R (Icc a b) j
    (∑ j, ∫ t in Icc a b, ‖actual P i U j t‖) ≤ C*probeH n + D ∧
      ‖bulkRemainderIntegral B P i U b - bulkRemainderIntegral B P i U a‖ ≤
        D + C*R*probeLog n*probeH n := by
  intro D
  obtain ⟨_,x,_,y⟩ := win (Icc a b) ⟨a,b,ha,ab,le_rfl,len,rfl⟩
  have l : Icc a b ⊆ Icc 0 s := Icc_subset_Icc ha bs
  have h := triangles p rp l measurableSet_Icc i U
  constructor
  · refine (Finset.sum_le_sum (fun j _ => (h j).2.1)).trans ?_
    rw [Finset.sum_add_distrib,starred_sum p rp l measurableSet_Icc]
    exact add_le_add x le_rfl
  · rw [remainder p ha ab bs]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, ∫ t in Icc a b, star P S ω i R j t) _).trans
      (add_le_add ?_ ?_)
    · rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => (h j).2.2))
    · simp_rw [fun j => (star_int p rp l measurableSet_Icc i j).2.2,←Finset.smul_sum]
      exact y

end
end CoulombR12.ForceDetails
