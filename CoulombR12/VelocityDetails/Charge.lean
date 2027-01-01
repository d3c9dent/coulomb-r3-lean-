import CoulombR12.VelocityDetails.Scale
import CoulombR12.VelocityCap.Ball

/-! The velocity slice, power identity and product with the tree cost in the extended nonnegative reals. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VelocityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (logOK Row radExp)
open Binned (Bound Near Pair near wt_le)
variable {N γ ν : ℝ}

theorem slice (np : 0 < N) (z : R3) (cp : 0 ≤ C) :
    (∫ x in ball z (C*scale N M ρ), ‖x‖⁻¹) ≤ 2*Real.pi*C^2*N^(-1+M+ρ:ℝ) := by
  rw [eq_scale np]
  refine (VelocityCap.cap z (by positivity : 0 ≤ C*N^radExp M ρ)).trans_eq ?_
  rw [mul_pow,←Real.rpow_mul_natCast np.le,show radExp M ρ*(↑(2:ℕ):ℝ) =
    -1+M+ρ by unfold radExp;push_cast;ring]
  ring

theorem identity (np : 0 < N) :
    N^(-M-h+δ) * (scale N M ρ ^ 2*N^(15*ν)) = N^(-1-(h-ρ)+δ+15*ν:ℝ) := by
  rw [eq_scale np,←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np]
  unfold radExp
  congr 1;push_cast;ring

theorem paid {Λ₀ V : ℝ≥0∞} (nn : 1 ≤ N) (cp : 0 ≤ C)
    (tree : Λ₀ ≤ ENNReal.ofReal (N^(δ-(M+h))))
    (localVol : V ≤ ENNReal.ofReal (C*(scale N M ρ^2*N^(15*ν))))
    (l : 12*b*L+10*γ+15*ν+δ ≤ h-ρ) :
    Λ₀ * V ≤ ENNReal.ofReal (C*N^(-1-12*b*L-10*γ:ℝ)) := by
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul' tree localVol).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),mul_left_comm,show δ-(M+h) = -M-h+δ by ring,
    identity np]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith)) cp)

end
end CoulombR12.VelocityDetails
