import CoulombR12.TreeReturns.Large
import CoulombR12.Route.Rates
import CoulombR12.FixedForce.Scales

/-! Common comparison tolerance on the simple tree. The logarithmic loss is absorbed uniformly over both speed bins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}

open Marks (raw wide)
variable {q : ℝ}

theorem target (nn : 1 ≤ N) (vp : 0 < v) (t : τ ≤ v/100)
    (speed : N^(-(v/10)) ≤ Q) (other : N^(-(v/10)) ≤ q) :
    raw N (v/8+2*τ) + radius N Q + wide N (v/40) q ≤ 3*raw N (v/5) := by
  have s := FixedForce.radius_le nn speed
  have r := FixedForce.upper nn other (v/40)
  have i : raw N (v/8+2*τ) ≤ raw N (v/5) := FixedForce.mono nn (by linarith)
  have j : radius N Q ≤ raw N (v/5) := s.trans (FixedForce.mono nn (by linarith))
  have k : wide N (v/40) q ≤ raw N (v/5) := r.trans (FixedForce.mono nn (by linarith))
  linarith only [i,j,k]

theorem uniform (vp : 0 < v) (t : τ ≤ v/100) (C r : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ Q q : ℝ, N^(-(v/10)) ≤ Q → N^(-(v/10)) ≤ q →
      C * Real.log N^r * (raw N (v/8+2*τ) + radius N Q + wide N (v/40) q) ≤
        raw N (v/5) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Route.absorb (3*C) r (by positivity) (show -(1/2:ℝ)+v/6 < -(1/2)+v/5 by linarith)]
      with N nn m Q q low hi
  have s := FixedForce.radius_le nn low
  have u := FixedForce.upper nn hi (v/40)
  have i : raw N (v/8+2*τ) ≤ raw N (v/6) := FixedForce.mono nn (by linarith)
  have j : radius N Q ≤ raw N (v/6) := s.trans (FixedForce.mono nn (by linarith))
  have k : wide N (v/40) q ≤ raw N (v/6) := u.trans (FixedForce.mono nn (by linarith))
  have e := add_le_add (add_le_add i j) k
  have l := Real.log_nonneg nn
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C * Real.log N^r)).trans ?_
  unfold raw
  refine le_trans ?_ m
  exact le_of_eq (by ring)

end
end CoulombR12.TreeReturns
