import CoulombR12.CycleFloor.Trunk

/-! The tree integral on the specified lower-radius events only uses bins with that radius bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleFloor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume
open Spread (Sample Limited tall fee atom PairBin px qx Bin bin)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {N T a s t c A R H p q u v C d : ℝ}
  {z : PhasePoint} {j : RoughPin} {ρ : RoughPin → ℝ≥0∞} {w : ℝ≥0∞}
open CycleDensity (Window BinFits posScale velScale to_bin_floor weight row Allows)
variable {B : ℝ} {E : I → Set RoughPin}

open CycleTrim (test test_m gross)
open Lag Returns CycleMotion
open Spread (Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {D : SimpleGraph V} {K : Set PhasePoint} {F : FlowData a T} {H : V → Force T}

open CycleDensity (row_m)
variable {N R b d L : ℝ} {U : Set (V → ℝ)} {k : ℕ} {ρ : I → RoughPin → ℝ≥0∞}

theorem tested (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (m : MeasurableSet K) (g : MeasurableSet U)
    (hn : 1 ≤ N) (r₀ : 1 ≤ R) (l : 0 ≤ L) (cp : 2*(R+4) ≤ C)
    (ct : Fintype.card V ≤ k)
    (me : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (e : ∀ i, MeasurableSet (E i)) (f : ∀ i, Fits N R T a L B (E i) (ρ i)) {Y : ℝ≥0∞}
    (pay₁ : ∀ z : I → Spread.PairBin N, openBin R C B z →
      gross h F H u v K U b d R C z ≤ Y) :
    integrate (pinLaw ρ) ((valid E).indicator (test h F H u v K U b d)) ≤
      Layout.penalty N (max 1 (weight C L)) k * Y := by
  let w := test h F H u v K U b d
  have mw : Measurable w := test_m h F H u v K U b d m g
  let μ := (Measure.pi fun _ : I => (volume : Measure RoughPin)).prod (volume : Measure PhasePoint)
  let j := fun z : I → Spread.PairBin N => fun y =>
    (if openBin R C B z then row a T R C z y else 0) * w y
  have mj (z) : Measurable (j z) := by
    by_cases o : openBin R C B z
    · simp only [j,ite_eq_left o]; exact (row_m z).mul mw
    simp only [j,ite_eq_right o,zero_mul]; exact measurable_const
  have mt := mw.indicator (valid_m e)
  rw [separate me fin mt,←split_pins (charged me mt)]
  refine le_trans (b:=∫⁻ y, ENNReal.ofReal (max 1 (weight C L))^Fintype.card I *
      (∑ z, j z y) ∂μ) (lintegral_mono fun y => ?_) ?_
  · unfold j chargePins
    by_cases o : y ∈ valid E
    swap
    · rw [indicator_of_notMem o,mul_zero];exact bot_le
    rw [indicator_of_mem o,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul' ((trunk f hn r₀ l cp y o).trans (mul_le_mul'
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) le_rfl)) le_rfl
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun z _ => mj z)),
    lintegral_finsetSum _ (fun z _ => mj z)]
  have e (z) : ∫⁻ y, j z y ∂μ ≤ Y := by
    by_cases o : openBin R C B z
    · simp only [j,ite_eq_left o]
      exact (split_pins ((row_m z).mul mw)).le.trans (pay₁ z o)
    simp [j,o]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ => e z)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul' (h.bin_charge (le_max_left _ _) ct) le_rfl

end
end CoulombR12.CycleFloor
