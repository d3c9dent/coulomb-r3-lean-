import CoulombR12.PinRate.Slow

/-! Uniform pricing constants and the two alternatives at a retained pin. -/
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

structure Budget (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (d R τ : ℝ) (n : ℕ) : Prop where
  li : Light w F.base A n τ
  ready : RelativeDate.Ready F S d (RelativeDate.factor F.toDensity) (2*R) (growth F.toDensity) τ n
  ct : count n τ
  cap : R ≤ (n:ℝ)
  fees : Volume.OrdinaryFees w F.base A n
  slow : fee w F.base A R n ≤ power n τ
  rate : 2*unitBallVolumeR3 ≤ (n:ℝ)^τ
  sum : 2 ≤ (n:ℝ)^τ
  tp : 0 < τ

theorem budget (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (h : Returns.returnCondition W F.toDensity)
    (dp : 0 < d) (rp : 0 < R) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Budget F S w A d R τ n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (light w F.base A tp),
    RelativeDate.ready F S h dp (RelativeDate.factor_pos _) (mul_pos two_pos rp)
      (Returns.growth_pos _) tp,counted tp,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    Volume.ordinary_fees w F.base A,mild w F.base A R τ tp,
    Returns.Subpower.const (2*unitBallVolumeR3) τ tp,Returns.Subpower.const 2 τ tp]
    with n a b c d e f g h
  exact ⟨a,b,c,d,e,f,g,h,tp⟩

def Hot (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (U : Returns.Force T) (o : Bool) (d R τ q : ℝ) (n : ℕ) :=
  {y : Sample | scale n y.2 ≤ R ∧ q ≤ scale n y.2 ∧
    Seen F.toDensity U o (nearby F S τ n) d q n y}

def region (F : FlowData a T) (S : Returns.Threshold W (Initial.law F.extended))
    (U : Returns.Force T) (o : Bool) (d R τ q : ℝ) (n : ℕ) :=
  band R q ∪ Hot F S U o d R τ q n

lemma combine (nn : 1 ≤ N) (tp : 0 < τ) (e : 2*unitBallVolumeR3 ≤ N^τ)
    (s : 2 ≤ N^τ) (qp : 0 < q) (U : Returns.Force T) :
    ENNReal.ofReal (N^τ) * ENNReal.ofReal (q^2) + price N τ q U ≤
      ENNReal.ofReal (N^(5*τ)*q^2*multiplier U q) := by
  have np := zero_lt_one.trans_le nn
  have b : 1 ≤ multiplier U q := Real.one_le_rpow
    (le_add_of_nonneg_right (div_nonneg U.cost_nn qp.le)) (by norm_num)
  have a := zero_le_one.trans b
  rw [price,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity [unitBallVolumeR3_nonneg])]
  apply ENNReal.ofReal_le_ofReal
  have z : 2*unitBallVolumeR3*N^(3*τ) ≤ N^(4*τ) :=
    (mul_le_mul_of_nonneg_right e (Real.rpow_nonneg np.le _)).trans_eq
      (by rw [←Real.rpow_add np];congr 1;ring)
  apply le_trans (b:=2*(N^(4*τ)*q^2*multiplier U q))
  · rw [two_mul (N^(4*τ)*q^2*multiplier U q)]
    exact add_le_add ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le nn (by linarith : τ ≤ 4*τ)) (sq_nonneg q)).trans
        (le_mul_of_one_le_right (by positivity) b))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (sq_nonneg q)) a)
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right s (Real.rpow_nonneg np.le _)).trans_eq
      (by rw [←Real.rpow_add np];congr 1;ring)) (sq_nonneg q)) a

end
end CoulombR12.PinRate
