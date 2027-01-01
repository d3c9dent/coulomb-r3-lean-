import CoulombR12.Moments.Pin

/-! A small moment outside the angular matching, and a uniform moment inside it. The constants for the latter do not depend on the physical amplification parameter. -/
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

namespace Lane
include w

theorem off (hx : Allowed B u r l d M e x) (h : ¬matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ threshold (Scales.params r l) P.N := by
  have a := w.absolute hx
  by_cases iso : Isolated B e u.ε
  · by_cases small : primary e ≤ P.N^(-u.ψ/100)
    · exact a.trans ((w.low iso small).trans w.limits.low)
    by_cases large : P.N^(-(1/10:ℝ)) ≤ Dates.mass B u e
    · have c : centred B u e := ⟨iso,(lt_of_not_ge small).le,
        large.trans (w.data.setup.physical w.data.test e)⟩
      have high := w.isolate hx.outside iso (Real.rpow_nonneg P.hN.le _) (hx.usual c)
      have ac : angle e ≤ P.N^(-(Scales.params r l).chi) :=
        le_of_not_ge (fun p => h ⟨iso,p⟩)
      have u := (mul_le_mul_of_nonneg_left ac (show 0 ≤ coeff cal (P.N^d) by
        unfold coeff; positivity [cal.cp,cal.pos3,P.hN])).trans w.limits.peak
      exact high.trans ((add_le_add u (w.limits.err.trans
        (allowance _ w.data.jump.one).1)).trans_eq (add_halves _))
    have weak : Dates.mass B u e ≤ P.N^(-1/10:ℝ) := by
      rw [neg_div]
      exact le_of_not_ge large
    have nn := mul_nonneg u.ap.le (log_pos_of_three_le w.data.setup.n₃).le
    exact a.trans ((amount_bound w.data e (Subset.refl _)).trans
      ((mul_le_mul_of_nonneg_left weak nn).trans w.limits.small))
  by_cases low : (e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2)
  · exact a.trans ((amount_weak w.data e (Subset.refl _)).trans (low.trans w.limits.weak))
  have z : recent B u r.p e := ⟨iso,lt_of_not_ge low⟩
  exact (recent_first w.data z hx.time (hx.near z)).trans w.limits.late

theorem angular_first (hx : Allowed B u r l d M e x) (h : matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ constant cal M := by
  obtain ⟨F,q,_,_,_,_,_,th,_⟩ := w.data.cert _ h.1
  have mn := zero_le_one.trans w.data.paid.fixed
  have a := w.isolate hx.outside h.1 mn (hx.fixed h)
  rw [theta_eq F q] at th
  exact a.trans (add_le_add (mul_le_mul_of_nonneg_left th
    (by unfold coeff; positivity [cal.cp,cal.pos3]))
    (w.limits.err.trans (allowance _ w.data.jump.one).2))

theorem matching :
    IsMatching LocalEdge.Adj {e : LocalEdge P | matched B u (Scales.params r l) e} :=
  w.angular.matching

end Lane

end
end CoulombR12.Moments
