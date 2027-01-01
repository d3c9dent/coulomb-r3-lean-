import CoulombR12.TreeReturns.Three
import CoulombR12.FixedForce.Scales

/-! The two low-branch terms are paid with their separate speed factors. The sum of the actual tolerances tends uniformly to zero below the mass-only split. -/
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

open MarkDetails (outside)

def lowP (N Q b v τ : ℝ) := outside N b τ + Marks.wide N (v/40) Q

theorem low (np : 0 < N) (qp : 0 < Q) :
    Q * N^(-a-b) * lowP N Q b v τ ^ 2 ≤
      2*N^(-1-a)*(Q*N^(4*τ)+N^(-b+v/20)) := by
  have y : Q * Marks.wide N (v/40) Q ^ 2 = N^(-1+v/20) := by
    have g := (MarkDetails.scales (C:=1) (v:=v/30) (b:=b) (τ:=τ) np qp).1
    simpa only [MarkDetails.hit,Marks.wide,one_mul,one_pow,
      show 3*(v/30)/4 = v/40 by ring,show 3*(v/30)/2 = v/20 by ring] using g
  have z := (MarkDetails.scales (C:=1) (v:=v) (b:=b) (τ:=τ) np qp).2
  have u : lowP N Q b v τ ^ 2 ≤ 2 * (outside N b τ ^ 2 + Marks.wide N (v/40) Q ^ 2) := by
    unfold lowP
    nlinarith only [sq_nonneg (outside N b τ-Marks.wide N (v/40) Q)]
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ Q*N^(-a-b))).trans_eq ?_
  calc
    _ = 2 * (Q * (N^(-a-b)*outside N b τ^2) +
        N^(-a-b)*(Q * Marks.wide N (v/40) Q ^ 2)) := by ring
    _ = _ := by
      rw [y,z,←Real.rpow_add np,←Real.rpow_add np,
        show -a-b+(-1+(b+4*τ)) = -1-a+4*τ by ring,
        show -a-b+(-1+v/20) = -1-a+(-b+v/20) by ring,
        Real.rpow_add np (-1-a) (4*τ),Real.rpow_add np (-1-a) (-b+v/20)]
      ring

theorem small (vp : 0 < v) (vu : v ≤ 1) (tiny : τ ≤ v/1000)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q b : ℝ, N^(-(1/3:ℝ)) ≤ Q → b ≤ 1-v/40 →
      lowP N Q b v τ ≤ ε := by
  have a : -(1/2:ℝ) + (1-v/40)/2+2*τ < 0 := by linarith
  have k : -(1/2:ℝ) + (v/40+(1/3:ℝ)/2) < 0 := by linarith
  have m : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),Route.constants (1/(ε/2)) (by positivity) a,
    Route.constants (1/(ε/2)) (by positivity) k] with N nn e g
  intro Q b l s
  rw [Real.rpow_zero,one_div,inv_mul_le_iff₀ m,mul_one] at e g
  refine (add_le_add (le_trans ?_ e) ((FixedForce.upper nn l (v/40)).trans g)).trans_eq
    (by ring : ε/2+ε/2=ε)
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

end
end CoulombR12.TreeReturns
