import CoulombR12.ForceWindow.Closed
import CoulombR12.BulkDetails.Main

/-! The estimates are insensitive to either endpoint of a window, including a zero length window. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceWindow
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
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}
open ForceSecant
open ForceScale
variable {F σ : ℝ}

theorem all_intervals (c : Claims B P S ω β γ C D i U a b R)
    (inside : Ioo a b ⊆ J) (outside : J ⊆ Icc a b) :
    (∑ j, ∫ t in J, ‖actual P i U j t - star P S ω i R j t‖) ≤
      ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) ∧
    (∑ j, ∫ t in J, ‖actual P i U j t‖) ≤
      D * probeH n + ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) ∧
    (∑ j, ∫ t in J, ‖actual P i U j t‖) ≤ (D+1)*probeH n ∧
    ‖bulkRemainderIntegral B P i U b - bulkRemainderIntegral B P i U a‖ ≤
      step B β C D * (probeLog n * Real.sqrt (probeH n)) *
        ((n:ℝ)^(-(1/2:ℝ)+γ)) * Real.exp (b/probeH n) := by
  have eq : J =ᵐ[volume] Icc a b := by
    filter_upwards [show Ioo a b =ᵐ[volume] Icc a b from Ioo_ae_eq_Icc] with t ht
    exact ⟨fun h => outside h,fun h => inside (ht.mpr h)⟩
  simp only [Measure.restrict_congr_set eq]
  exact ⟨c.1,c.2.1,c.2.1.trans c.2.2.1,c.2.2.2⟩

theorem closed_probes {w' : Fin m → ℝ} (h : probeAll S K D m w' ω) : probeGood S K D m w' ω := by
  intro r s a b k TG i f
  obtain ⟨x,y⟩ := h r s a b TG i f
  refine ⟨x,?_⟩
  rintro J ⟨a₁,b₁,l,e,u,w,rfl⟩
  exact y a₁ b₁ l e u w _ Ioo_subset_Icc_self Subset.rfl

end
end CoulombR12.ForceWindow
