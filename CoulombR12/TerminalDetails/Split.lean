import CoulombR12.TerminalDetails.Velocity

/-! The exact prescribed-terminal saving with both velocity scales, arbitrary fixed logarithmic powers and the original split. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TerminalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Returns Exceptional Asymptotics
open CoulombR12.Tree (μ₁)
open Initial (ud regularity)
open FirstEquality (power power_le power_plus)
open LaunchPrice (cut scale)
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size Scales.levels
variable {n J₀ : ℕ} {T C L D c p r q d x y v Q ψ τ ε b a δ G M N : ℝ}
    {K K' : Set PhasePoint} {X Y Z : Curve} {P : Density T}
    {w : Coordinates.Range}

lemma density_fin (T : ℝ) : density T ≠ ⊤ := by
  unfold density
  exact ENNReal.mul_ne_top isCompact_Icc.measure_ne_top ENNReal.ofReal_ne_top

theorem gain (T : ℝ) (nn : 1 ≤ (n:ℝ)) :
    price T n ≤ (density T+1) * power n (-Fan.η/4) := by
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_right (power_le nn (by norm_num [ud,Fan.η])) _)
    (power_le nn (by norm_num [ud,regularity,Fan.η]))

theorem fine_gain (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r *
      ((n:ℝ)^(-2*ud)+(n:ℝ)^(ud-regularity))) =o[atTop]
      (fun n : ℕ => (n:ℝ)^(-Fan.η/4)) := by
  simp_rw [mul_add]
  exact (OrdinaryPins.small (by norm_num [Fan.η,ud]) C r).add
    (OrdinaryPins.small (by norm_num [Fan.η,ud,regularity]) C r)

theorem split : -1+Fan.η/6-Fan.η/4 = -1-Fan.η/12 := by ring

theorem combined (T : ℝ) (nn : 1 ≤ (n:ℝ)) (hi : 1-Fan.η/6 ≤ b)
    {W F₀ : ℝ≥0∞} (inverse : W ≤ power n (-b+δ)) (pin : F₀ ≤ price T n) :
    W * F₀ ≤ (density T+1) * power n (-1-Fan.η/12+δ) := by
  refine (mul_le_mul' inverse (pin.trans (gain T nn))).trans ?_
  rw [mul_left_comm,←power_plus (zero_lt_one.trans_le nn)]
  exact mul_le_mul_right (power_le nn (by linarith only [hi,split])) _

end
end CoulombR12.TerminalDetails
