import CoulombR12.AnchorDetails.Energy
import CoulombR12.IntervalAnchor.AnchorMotion

/-! The actual comparison orbit solves the untruncated equation throughout the physical interval. Its separation bound is only asserted at nonnegative times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open CoulombR12.Tree (μ₀ μ₁)
open Restoration (R)
open scoped Interval
variable {B : IntervalBackground} {N s t C τ δ χ ν Q M : ℝ} {X : ℝ → Pair} {x : Pair}

theorem physical (a : Init N C x) (b : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    let P := runOnInterval B N C s x
    DifferentialOnInterval B N P t ∧ 1/(N*(1+capOnInterval B C^2)) < ‖sep (P t)‖ ∧
      |deriv (fun u => energy N (P u)) t| ≤ 4*B.Emax*(1+energy N (P t)) := by
  intro P
  have m := exact_runOnInterval a b ht
  have j := stayOnInterval a b t ht
  refine ⟨m,?_,(work a.pn m ((th_posOnInterval B a.pn C).trans j)).2⟩
  rw [show 1/(N*(1+capOnInterval B C^2)) = thresholdOnInterval B N C by
    unfold thresholdOnInterval
    simp [div_eq_mul_inv,mul_comm] ]
  exact j

end
end CoulombR12.AnchorDetails
