import CoulombR12.ForceDetails.Norm

/-! The cost of the starred force on any finite exceptional set, with its cardinality explicit. -/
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

theorem sample (p : IsPhysicalSystem B S ω s P) (rp : 0 < R) (np : 1 < n)
    (l : J ⊆ Icc 0 b) (bs : b ≤ s) (mj : MeasurableSet J)
    (single : probeSingleBounds (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b C)
    (card : (H.card:ℝ) ≤ D*n*R^2*probeH n) (cp : 0 ≤ C) :
    (∑ j ∈ H, ∫ t in J, ‖star P S ω i R j t‖) ≤
      (n:ℝ)⁻¹*(H.card*(C*probeLog n/R)) ∧
    (n:ℝ)⁻¹*((H.card:ℝ)*(C*probeLog n/R)) ≤ D*C*R*probeLog n*probeH n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp := probeLog_pos np
  rw [starred_sum p rp (l.trans (Icc_subset_Icc_right bs)) mj]
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (C*probeLog n/R) ?_ |>.trans ?_) (by positivity)
    · intro j _
      obtain ⟨x,v,y,u⟩ := paths p bs i j
      exact (probeSingularIntegral_le_singleBound rp x v y u l).trans (single j).1
    · simp
  · calc
      _ ≤ (n:ℝ)⁻¹*((D*n*R^2*probeH n)*(C*probeLog n/R)) := by gcongr
      _ = _ := by field_simp

end
end CoulombR12.ForceDetails
