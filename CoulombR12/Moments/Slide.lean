import CoulombR12.Moments.Lag

/-! Delay at an arbitrary path edge. For a weak edge only its distance from the median matters. The recent case pays the shorter time scale multiplied by physical weight. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)
open CoulombR3.Section3.PinMoment (growth delay perPin perPin_nn edge
  left right synchronized loop_in beside pathIntegral)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
variable {Δ v₁ : ℝ} {i₀ : LocalEdge P}
    {C : Finset (Sym2 H.verts)} {j₁ i₁ : Sym2 H.verts}
variable (lim : Limits (Scales.params r l) cal u k K d a P.N)
    (h : Lag B u a Δ e i₀)
    (hx : Allowed B u r l d M i₀ x)
    (pres : weak B u r.p i₀ → Flexible B u K i₀ x)

namespace Lag
include h

theorem nn : 0 ≤ Δ := (abs_nonneg _).trans h.gap

include w lim hx

theorem high_edge (iso : Isolated B i₀ u.ε) (height : P.N^(-u.ψ/100) ≤ primary i₀) :
    |x-median B u i₀| ≤ 2*K*Real.log P.N^2*P.N^d*Δ := by
  have c : centred B u i₀ := ⟨iso,height,
    (Real.rpow_le_rpow_of_exponent_le w.data.jump.one
      (by linarith [lim.size] : -(1/10:ℝ) ≤ -a)).trans
      ((h.heavy.le.trans h.order).trans (w.data.setup.physical w.data.test i₀))⟩
  have t : |x-centre i₀| ≤ P.N^d*duration i₀ := hx.usual c
  have v : |median B u i₀-centre i₀| ≤ P.N^d*duration i₀ :=
    (w.by_median hx.outside).usual c
  have m := (quart_width w iso).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right lim.width (sq_nonneg _)) h.width
      (quart_pos w.data.setup B u i₀) (by positivity [zero_lt_one.trans_le lim.kp]))
  have b := mul_le_mul_of_nonneg_left m (Real.rpow_nonneg P.hN.le d)
  linarith only [b,t,v,abs_sub_le x (centre i₀) (median B u i₀),
    abs_sub_comm (centre i₀) (median B u i₀)]

include pres

theorem early (notRecent : ¬recent B u r.p i₀) :
    |x-median B u i₀| ≤ 2*K*Real.log P.N^2*P.N^d*Δ := by
  by_cases weak : Dates.weak B u r.p i₀
  · have g := pres weak
    have kp := zero_lt_one.trans_le lim.kp
    apply le_trans g
    apply le_trans (mul_le_mul_of_nonneg_left h.width
      (by positivity : 0 ≤ 2*K*Real.log P.N^2))
    rw [mul_assoc (2*K*Real.log P.N^2)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (nn h) w.data.paid.power) (by positivity)
  by_cases iso : Isolated B i₀ u.ε
  · exact high_edge w lim h hx iso (le_of_not_gt fun a => weak (Or.inl ⟨iso,a⟩))
  exact False.elim (notRecent ⟨iso,lt_of_not_ge fun a => weak (Or.inr ⟨iso,a⟩)⟩)

theorem move :
    |pin x-pin (median B u e)| * Dates.mass B u e ≤ delay (Scales.params r l) K d a P.N := by
  have kp := zero_lt_one.trans_le lim.kp
  have np := P.hN
  have ln : 1 ≤ Real.log P.N^2 := one_le_pow₀ (one_lt_log_of_three_le w.data.setup.n₃).le
  have y := le_mul_of_one_le_left (nn h)
    (one_le_mul_of_one_le_of_one_le ln w.data.paid.power)
  have bound : Δ ≤ growth K d P.N * Δ :=
    le_mul_of_one_le_left (nn h) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) ln) w.data.paid.power)
  have z := mul_le_mul_of_nonneg_left h.test (show 0 ≤ growth K d P.N by unfold growth; positivity)
  rw [←mul_assoc] at z
  have n : 0 ≤ Dates.mass B u e := measureReal_nonneg
  have cut : |pin x-pin (median B u e)| ≤ |x-median B u e| := abs_sub_posPrefixTime_le _ _
  have raw := cut.trans (abs_sub_le x (median B u i₀) (median B u e))
  by_cases late : recent B u r.p i₀
  · have w₀ := ((w.data.actual.classes i₀).resolve_left late.1).resolve_left late.2.not_ge
    have xx := hx.near late
    have yy := (w.by_median hx.outside).near late
    have dist : |x-median B u i₀| ≤ 2*P.N^(-(3/100:ℝ)) := by
      rw [abs_le]
      constructor <;> linarith [xx.1,xx.2,yy.1,yy.2]
    apply (mul_le_mul_of_nonneg_right (raw.trans (add_le_add dist (h.gap.trans bound))) n).trans
    unfold delay
    rw [add_mul,add_comm,Real.rpow_add np,←mul_assoc (2:ℝ)]
    exact add_le_add z (mul_le_mul_of_nonneg_left (h.order.trans w₀.1) (by positivity))
  have g : |pin x-pin (median B u e)| ≤ growth K d P.N * Δ := by
    unfold growth
    linarith only [y,raw,h.gap,early w lim h hx pres late]
  exact (mul_le_mul_of_nonneg_right g n).trans (z.trans (le_add_of_nonneg_right (by positivity)))

theorem bill (regular : ¬matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ perPin (Scales.params r l) K u.A d a P.N := by
  have fee := w.off (w.by_median (fun tag => False.elim (h.ordinary tag))) regular
  refine (first_shift e w.data.setup.h0 measurableSet_Icc (Subset.refl _) _ _).trans
    (add_le_add fee ?_)
  refine (mul_le_mul_of_nonneg_left (amount_bound w.data e (Subset.refl _))
    (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (move w lim h hx pres)
    (mul_nonneg u.ap.le (log_pos_of_three_le w.data.setup.n₃).le)

end Lag

end
end CoulombR12.Moments
