import CoulombR12.PinDetails.Small

/-! Synchronized displacement before the chord test is applied. Delay is still charged against the actual span and physical mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1

open Moments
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

include w lim h hx pres

theorem delta :
    |pin x-pin (median B u e)| * Dates.mass B u e ≤
      growth K d P.N * Δ * Dates.mass B u e +
        2 * P.N^(-(3/100:ℝ)+4*(Scales.params r l).sigma) := by
  have kp := zero_lt_one.trans_le lim.kp
  have np := P.hN
  have ln : 1 ≤ Real.log P.N^2 := one_le_pow₀ (one_lt_log_of_three_le w.data.setup.n₃).le
  have y := le_mul_of_one_le_left (Lag.nn h)
    (one_le_mul_of_one_le_of_one_le ln w.data.paid.power)
  have bound : Δ ≤ growth K d P.N * Δ :=
    le_mul_of_one_le_left (Lag.nn h) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) ln) w.data.paid.power)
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
    rw [add_mul,add_comm,Real.rpow_add np,←mul_assoc (2:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.order.trans w₀.1) (by positivity))
  have g : |pin x-pin (median B u e)| ≤ growth K d P.N * Δ := by
    unfold growth
    linarith only [y,raw,h.gap,Lag.early w lim h hx pres late]
  exact (mul_le_mul_of_nonneg_right g n).trans (le_add_of_nonneg_right (by positivity))

theorem chord (regular : ¬matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤
      P.N^(-(Scales.params r l).chi/2)/4 + u.A*Real.log P.N *
        ((1+2*K)*Real.log P.N^2*P.N^d * Δ * Dates.mass B u e +
          2 * P.N^(-(3/100:ℝ)+4*(Scales.params r l).sigma)) := by
  have fee := w.off (w.by_median (fun tag => False.elim (h.ordinary tag))) regular
  refine (first_shift e w.data.setup.h0 measurableSet_Icc (Subset.refl _) _ _).trans
    (add_le_add fee ?_)
  refine (mul_le_mul_of_nonneg_left (amount_bound w.data e (Subset.refl _))
    (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (delta w lim h hx pres)
    (mul_nonneg u.ap.le (log_pos_of_three_le w.data.setup.n₃).le)


end
end CoulombR12.PinDetails
