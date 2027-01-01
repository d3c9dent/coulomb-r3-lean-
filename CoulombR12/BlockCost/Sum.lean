import CoulombR12.BlockCost.Count
import CoulombR12.BlockCost.Total

/-! Normalize by the tree target and absorb the two logarithmic scale choices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run
open CoulombR3.Section2.Background
open BlockVolume (Index date targets sliceCost)
open FirstEquality (power power_plus power_le)
variable {θ : ℝ}

def due (F : FlowData a T) (J : Set PhasePoint) (n : ℕ) (q h τ ρ C M A θ δ s : ℝ) :=
  power n (1+10*θ) * (constant n δ * expense (launchSet F J n q τ ρ C M A) n q h τ s)

lemma normalize (np : 0 < (n:ℝ)) (x : ℝ≥0∞) :
    power n (1+10*θ)*x * power n (-1-10*θ) = x := by
  rw [mul_right_comm,←power_plus np,show (1:ℝ)+10*θ+(-1-10*θ)=0 by ring,
    FirstEquality.power_zero,one_mul]

lemma total (pr : Price F C A n τ) (band : Band n q h ξ)
    (cap : PinDensity.Capacity F J A C M τ n) (tp : 0 < τ)
    (rp : 0 ≤ ρ) (ru : ρ+τ ≤ 1/12) (saving : 2*ρ+8*τ+10*θ ≤ ξ+δ) :
    (∑ i : Index T (step n q h), due F J n q h τ ρ C M A θ δ (date _ _ i)) ≤
      power n (-τ) := by
  unfold due
  rw [←Finset.mul_sum]
  refine (mul_le_mul_right (mass (δ:=δ) pr band cap tp rp ru) _).trans ?_
  rw [←power_plus (zero_lt_one.trans_le pr.nn)]
  exact power_le pr.nn (by linarith only [saving])

lemma sum_codes (np : 0 < (n:ℝ)) (K : ℝ≥0∞)
    (l : (Fintype.card (Code n):ℝ≥0∞) ≤ power n τ) :
    ∑ _ : Code n, K * power n (-τ) ≤ K := by
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_right (mul_le_mul_left l _) _).trans_eq ?_
  rw [←power_plus np,add_neg_cancel,FirstEquality.power_zero,mul_one]

end
end CoulombR12.BlockCost
