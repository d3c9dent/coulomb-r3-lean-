import CoulombR12.ForceWindow.Comparison
import CoulombR12.ForceDetails.Both

/-! Deduce the leading Cprobe + 1 impulse bound and the short signed increment estimate from the very same comparison. -/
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

def step (B : VlasovBackground) (β C D : ℝ) := 2*(ForceScale.constant B β C D + D)

theorem step_pos (B : VlasovBackground) (β C : ℝ) (dp : 0 < D) : 0 < step B β C D :=
  mul_pos (by norm_num) (add_pos (constant_pos B β C dp) dp)

/-- All three bounds on the same window and for exactly the same probe scale. -/
def Claims (B : VlasovBackground) (P : GroupSystem n) (S : CharacteristicSample B n Ω)
    (ω : Ω) (β γ C D : ℝ) (i : Fin n) (U : Finset (Fin n)) (a b R : ℝ) : Prop :=
  (∑ j, error P S ω i U R (Icc a b) j) ≤
    ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) ∧
  (∑ j, ∫ t in Icc a b, ‖actual P i U j t‖) ≤
    D * probeH n + ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) ∧
  D * probeH n + ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) ≤
    (D+1)*probeH n ∧
  ‖bulkRemainderIntegral B P i U b - bulkRemainderIntegral B P i U a‖ ≤
    step B β C D * (probeLog n * Real.sqrt (probeH n)) *
      ((n:ℝ)^(-(1/2:ℝ)+γ)) * Real.exp (b/probeH n)

theorem read (p : IsPhysicalSystem B S ω s P) (z : Prepared B β γ C D F n)
    (dp : 0 < D) (ha : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) (len : b-a ≤ probeH n)
    (rp : 0 < R) (high : R ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ)) (top : R ≤ 2 * bulkRho n γ b)
    (win : probeWindowBounds B (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R b D)
    (comp : (∑ j, error P S ω i U R (Icc a b) j) ≤
      ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n)) :
    Claims B P S ω β γ C D i U a b R := by
  obtain ⟨e,h⟩ := both p rp ha ab bs win len U
  refine ⟨comp,e.trans (add_le_add le_rfl comp),by linarith [z.finish R high],h.trans ?_⟩
  have pt := constant_pos B β C dp
  have lp : 0 < probeLog n := by linarith [z.log]
  have k := (window (show 1 ≤ probeLog n by linarith [z.log])).2.2.1
  calc
    _ ≤ ForceScale.constant B β C D * R * probeLog n * Real.sqrt (probeH n) +
        D * R * probeLog n * Real.sqrt (probeH n) :=
      add_le_add comp (by gcongr)
    _ = (ForceScale.constant B β C D + D)*R*probeLog n*Real.sqrt (probeH n) := by ring
    _ ≤ (ForceScale.constant B β C D + D)*(2*bulkRho n γ b)*probeLog n*Real.sqrt (probeH n) := by gcongr
    _ = _ := by unfold step bulkRho; ring

end
end CoulombR12.ForceWindow
