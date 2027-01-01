import CoulombR12.PinRate.Budget

/-! Uniform squared-radius estimate for a retained edge and its version with one prescribed force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

open Returns.Chart (multiplier multiplier_pos)
open RelativeDate (Seen)
open OrdinaryCost (nearby)
open Returns (growth)
variable {cal₀ : Calibration F.base}
    (li : Light w F.base A n τ) (vp : 0 ≤ v)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (ready : RelativeDate.Ready F S d (RelativeDate.factor F.toDensity) (2*R) (growth F.toDensity) τ n)
    (counted₁ : count n τ) (cap : R ≤ (n:ℝ))
    (cost : U.cost ≤ 1) (floorq : (n:ℝ)^(-(1:ℝ)) ≤ q)
    (hi : ∀ y ∈ Y, scale n y.2 ≤ R ∧ q ≤ scale n y.2 ∧
      Seen F.toDensity U o (nearby F S τ n) d q n y)

variable (b : Budget F S w A d R τ n)

include b vp off out cost floorq in
theorem bound (vl : v ≤ 1/18) (sh : Volume.Shell br) (o : Bool) :
    (volume.prod (laws w cal₀ A v sh J j)) (region F S U o d R τ q n) ≤
      ENNReal.ofReal ((n:ℝ)^(5*τ)*q^2*multiplier U q) := by
  have nn : 1 ≤ (n:ℝ) := by linarith [b.li.nn]
  have qp := (Real.rpow_pos_of_pos (zero_lt_one.trans_le nn) _).trans_le floorq
  have s := (slow (cal:=cal₀) vp off out b.fees vl sh qp R).trans (mul_le_mul_left b.slow _)
  have i := integral (Y:=Hot F S U o d R τ q n) (cal₀:=cal₀) b.li vp off out
    b.ready b.ct b.cap cost floorq (fun _ h => h) sh
  exact (measure_union_le _ _).trans
    ((add_le_add s i).trans (combine nn b.tp b.rate b.sum qp U))

include b vp off out in
theorem unforced (vl : v ≤ 1/18) (sh : Volume.Shell br) (o : Bool)
    {ξ : ℝ} (x : 0 ≤ ξ) :
    (volume.prod (laws w cal₀ A v sh J j)) (region F S 0 o d R τ (Marks.raw n ξ) n) ≤
      power n (-1+2*ξ+5*τ) := by
  have nn : 1 ≤ (n:ℝ) := by linarith [b.li.nn]
  have np := zero_lt_one.trans_le nn
  have l : (n:ℝ)^(-(1:ℝ)) ≤ Marks.raw n ξ :=
    Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  refine (bound (cal₀:=cal₀) vp off out (by simp : (0:Returns.Force T).cost ≤ 1)
    l b vl sh o).trans_eq ?_
  rw [multiplier,Returns.Force.cost_zero,zero_div,add_zero,Real.one_rpow,mul_one,Marks.raw,
    ←Real.rpow_mul_natCast np.le,←Real.rpow_add np,FirstEquality.power]
  congr 2
  push_cast
  ring

end
end CoulombR12.PinRate
