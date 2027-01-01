import CoulombR12.CycleTrim.Pins
import CoulombR3.Section3.SpreadInstalled

/-! Pay a single logarithmic penalty per retained pin and remove the choice of bins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrim
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion
open Spread (Loop atom atom_m skim skim_m trim roundTrip Layout liftOut)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T C Q : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {K : Set PhasePoint} {c : Loop V}

open CycleDensity
variable {N R b d L : ℝ} {U : Set (V → ℝ)} {k : ℕ} {ρ : I → RoughPin → ℝ≥0∞}

theorem tested (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (m : MeasurableSet K) (g : MeasurableSet U)
    (hn : 1 ≤ N) (r₀ : 1 ≤ R) (l : 0 ≤ L) (cp : 2*(R+4) ≤ C)
    (ct : Fintype.card V ≤ k)
    (me : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (f : ∀ i, Fits N R T a L (ρ i)) {Y : ℝ≥0∞}
    (pay₁ : ∀ z : I → Spread.PairBin N, (∀ i, BinFits N R C (z i)) →
      gross h F H u v K U b d R C z ≤ Y) :
    integrate (pinLaw ρ) (test h F H u v K U b d) ≤
      Layout.penalty N (max 1 (weight C L)) k * Y := by
  let w := test h F H u v K U b d
  have mw : Measurable w := test_m h F H u v K U b d m g
  let μ := (Measure.pi fun _ : I => (volume : Measure RoughPin)).prod (volume : Measure PhasePoint)
  let j := fun z : I → Spread.PairBin N => fun y => row a T R C z y * w y
  have mj (z) : Measurable (j z) := (row_m z).mul mw
  rw [separate me fin mw,←split_pins (charged me mw)]
  refine le_trans (b:=∫⁻ y, ENNReal.ofReal (max 1 (weight C L))^Fintype.card I *
      (∑ z, j z y) ∂μ) (lintegral_mono fun y => ?_) ?_
  · unfold j chargePins
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul' ((trunk f hn r₀ l cp y).trans (mul_le_mul'
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) le_rfl)) le_rfl
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun z _ => mj z)),
    lintegral_finsetSum _ (fun z _ => mj z)]
  have e (z) : ∫⁻ y, j z y ∂μ ≤ Y := by
    by_cases o : ∀ i, BinFits N R C (z i)
    · exact (split_pins (mj z)).le.trans (pay₁ z o)
    have z₀ (y : Config I) : j z y = 0 := by
      have a₀ : y ∉ {x : Config I | Allows a T R C z (fun i => (x.1 i).1)} := fun l => o l.1
      unfold j row
      rw [indicator_of_notMem a₀,zero_mul]
    simp [z₀]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ => e z)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul' (h.bin_charge (le_max_left _ _) ct) le_rfl

end
end CoulombR12.CycleTrim
