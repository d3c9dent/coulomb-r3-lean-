import CoulombR12.RepeatDetails.Distance
import CoulombR12.RepeatTree.Settle
import CoulombR12.PaperPowers.Loss

/-! Restore the repeat-tree inverse and the exact gain 7/100, with an arbitrary constant multiplying the comparison error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RepeatDetails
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
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)

open TreeVolume (here)
open VelocityTest (on_interval)
open PinMoment (pin)
variable {N R : ℝ}

def expTree (w : Coordinates.Range) := -1+3*w.p.sigma+w.p.a+PaperPowers.charge w.g w.α

theorem price (w : Coordinates.Range) (nn : 1 ≤ (n:ℝ)) :
    RepeatTree.price w n ≤ ENNReal.ofReal ((n:ℝ)^expTree w) := by
  unfold RepeatTree.price RepeatTree.cost Binned.extra expTree PaperPowers.charge
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le nn
  linarith only [show (0:ℝ) ≤ ((w.g:ℝ)+1)^3*w.α by positivity [w.ha]]

theorem ratio (np : 0 < N) :
    TreeVolume.allowance N / VelocityTest.lag N = N^(-(7/100:ℝ)) := by
  rw [TreeVolume.allowance,VelocityTest.lag,←Real.rpow_sub np]
  congr 1;norm_num

theorem fits (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*TreeVolume.allowance n ≤ VelocityTest.lag n := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 0] with n u np
  have h : C ≤ (n:ℝ)^((7:ℝ)/100) := u
  unfold TreeVolume.allowance VelocityTest.lag
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [←Real.rpow_add np]
  exact le_of_eq (by congr 1;norm_num)

theorem paid (w : Coordinates.Range) (nn : 1 ≤ (n:ℝ)) {U V : ℝ≥0∞}
    (u : U ≤ RepeatTree.price w n)
    (v : V ≤ ENNReal.ofReal (C*(L*TreeVolume.allowance n / VelocityTest.lag n))) :
    U*V ≤ ENNReal.ofReal (C*L*(n:ℝ)^(expTree w-7/100:ℝ)) := by
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul' (u.trans (price w nn)) v).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),mul_div_assoc,ratio np,
    sub_eq_add_neg,Real.rpow_add np]
  exact le_of_eq (by congr 1;ring)

end
end CoulombR12.RepeatDetails
