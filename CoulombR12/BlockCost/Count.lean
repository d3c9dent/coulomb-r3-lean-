import CoulombR12.BlockCost.Scale

/-! Only two logarithmic bands are needed; no grid-size factor is charged. -/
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

abbrev Code (n : ℕ) := Selection.Scale n × Selection.Scale n

theorem count (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Code n):ℝ≥0∞) ≤ power n τ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Passages.Individual.local_shellCount_eventually (half_pos tp)),eventually_gt_atTop (0:ℕ)] with n c nn
  have e : (Selection.levels n:ℝ) ≤ (n:ℝ)^(τ/2) := c.le
  rw [show Fintype.card (Code n) = Selection.levels n * Selection.levels n by
    simp [Code,Selection.Scale],← ENNReal.ofReal_natCast,FirstEquality.power,Nat.cast_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_self_le_mul_self (by positivity) e).trans_eq
    (by rw [←Real.rpow_add (by positivity : 0 < (n:ℝ)),add_halves]))

def speed (n : ℕ) (i : Code n) := Initial.dyad (n:ℝ)⁻¹ i.1.val
def peak (n : ℕ) (i : Code n) := Initial.dyad 1 i.2.val

lemma shell (np : 0 < (n:ℝ)) (lo : (n:ℝ)⁻¹ ≤ q) (qu : q ≤ 1)
    (hp : 1 ≤ h) (hu : h ≤ n) :
    ∃ i : Code n, q ∈ Icc (speed n i) (2*speed n i) ∧ h ∈ Icc (peak n i) (2*peak n i) := by
  obtain ⟨i,l⟩ := Selection.shell np (inv_pos.mpr np) lo
    (show q ≤ (n:ℝ)*(n:ℝ)⁻¹ by rwa [mul_inv_cancel₀ np.ne'])
  obtain ⟨j,k⟩ := Selection.shell np zero_lt_one hp (by rwa [mul_one])
  exact ⟨(i,j),l,k⟩

end
end CoulombR12.BlockCost
