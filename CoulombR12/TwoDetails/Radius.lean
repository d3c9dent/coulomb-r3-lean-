import CoulombR12.TwoFee.Reading
import CoulombR12.ChosenTimes.Reading
import CoulombR12.Route.Rates
import CoulombR12.PairKernel.Reward

/-! From the prescribed physical time inequality derive the upper bound on p, the lower bound on q and strict smallness of all three choices of P, including restored bridges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

open PinMoment (pin)
open TwoChords.Paper (realPhase)
open PairKernel (Facts)
variable {B : VlasovBackground} {A : Graph.Settings} {U : Calibration B} {α d : ℝ}

/-- The raw dyadic upper scale uses the physical radius at the positive part of the time. -/
theorem radius (h : Facts B w A U P) (ht : t ≤ P.t₁)
    (y : TwoFee.Bin P.N (realPhase P e.left e.right t) p q)
    (d₂ : Pins.scaleAt e t ≤ P.N^(-1/2+δ) * (Dates.mass B A e)^(-1/2:ℝ))
    (low : P.N^(-(4*α)) ≤ Dates.mass B A e) :
    p ≤ 2*P.N^(-1/6+δ+2*α) ∧ P.N^(-(1/3:ℝ)) ≤ q := by
  have m : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht h.start.2⟩
  have u := h.lower e.left e.right e.property.2.2 _ m
  have pq := Real.rpow_pos_of_pos P.hN (-(1/3:ℝ))
  refine ⟨?_,u.trans y.q₁⟩
  have a : p ≤ 2 * P.r e.left e.right (pin t) := y.p₂
  have g := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.hN _) low
    (by norm_num : (-1/2:ℝ) ≤ 0)
  rw [←Real.rpow_mul P.hN.le,show -(4*α)*(-1/2:ℝ) = 2*α by ring] at g
  rw [Pins.scaleAt,min_eq_left (show max t 0 ≤ P.t₁ from m.2)] at d₂
  have z := d₂.trans (mul_le_mul_of_nonneg_left g (Real.rpow_nonneg P.hN.le _))
  have r := mul_le_mul_of_nonneg_left u (h.sep e _ m).le
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_mul_le_mul_right _ pq
  refine (r.trans z).trans_eq ?_
  rw [←Real.rpow_add P.hN,←Real.rpow_add P.hN]
  congr 1
  ring

theorem small (a : δ+2*α < 1/6) (m : 3*μ < 1/2) (v : 3*d < 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, p ≤ 2*N^(-1/6+δ+2*α) →
      p < 1 ∧ p+boxScaleP0 N d < 1 ∧ TwoFee.lifted N μ p < 1 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Route.absorb 6 0 (by norm_num) (show -(1/6:ℝ)+δ+2*α < 0 by linarith),
    Route.absorb 3 0 (by norm_num) (show -(1/2:ℝ)+3*d < 0 by linarith)]
    with N nn i j p h
  simp only [Real.rpow_zero,mul_one,neg_div] at i j h
  have np := zero_lt_one.trans nn
  have u := Real.rpow_lt_one_of_one_lt_of_neg nn (show -(1/2:ℝ)+3*μ < 0 by linarith)
  rw [boxScaleP0,←Real.rpow_add np,TwoFee.lifted]
  have y : p < 1 := by linarith only [h,i]
  exact ⟨y,by linarith only [h,i,j],max_lt y u⟩

end
end CoulombR12.TwoDetails
