import CoulombR12.Warm.Smooth
import CoulombR3.Section4.SingularityTagged

/-! The local integrability obstruction at zero noise. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Section2.Particles
open CoulombR3.Section4.InitialWindow (rho)
open CoulombR3.Section4.Averages
open CoulombR12.Window (speed speed_nn speed_bound occupied rho_c1)
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace InnerProductSpace Interval ContDiff
variable {n k : ℕ} {r R b p s t u M : ℝ} {i j : Fin n}
    {x₀ y₀ v₀ w₀ : R3} {I : Datum} {z : PhasePoint}

/-- The local threshold and its implication for the cited exponent in the
introduction, using the two kernel lemmas in ATG. -/
theorem obstruction (hr : 0 < r) (c : s < (19-Real.sqrt 265)/16) (d : 0 < 3+2*s) :
    3/2 < 6/(3+2*s) ∧
    ¬ IntegrableOn (fun y : R3 => ‖coulombK y‖ ^ (6/(3+2*s))) (ball 0 r) := by
  have l := CoulombR3.Section4.Singularity.criterion d c
  exact ⟨l,mt (CoulombR3.Section4.Singularity.kernel_power _ hr).mp (not_lt_of_gt l)⟩

end
end CoulombR12.SingularMoment
