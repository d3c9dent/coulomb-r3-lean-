import CoulombR12.PinDetails.Savings

/-! Uniform little-o for the measured pin and the physical median in the same copy. Includes the recent and weak cases. -/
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

include w in
theorem decay (sh : Sharp (Scales.params r l) cal u d P.N) (hx : Allowed B u r l d M e x) (h : ¬matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ target (Scales.params r l) P.N := by
  have a := w.absolute hx
  by_cases iso : Isolated B e u.ε
  · by_cases small : primary e ≤ P.N^(-u.ψ/100)
    · exact a.trans ((w.low iso small).trans sh.low)
    by_cases large : P.N^(-(1/10:ℝ)) ≤ Dates.mass B u e
    · have c : centred B u e := ⟨iso,(lt_of_not_ge small).le,
        large.trans (w.data.setup.physical w.data.test e)⟩
      have high := w.isolate hx.outside iso (Real.rpow_nonneg P.hN.le _) (hx.usual c)
      have ac : angle e ≤ P.N^(-(Scales.params r l).chi) :=
        le_of_not_ge (fun p => h ⟨iso,p⟩)
      have u := (mul_le_mul_of_nonneg_left ac (show 0 ≤ coeff cal (P.N^d) by
        unfold coeff; positivity [cal.cp,cal.pos3,P.hN])).trans sh.peak
      exact high.trans ((add_le_add u sh.err).trans_eq (add_halves _))
    have weak : Dates.mass B u e ≤ P.N^(-1/10:ℝ) := by
      rw [neg_div]
      exact le_of_not_ge large
    have nn := mul_nonneg u.ap.le (log_pos_of_three_le w.data.setup.n₃).le
    exact a.trans ((amount_bound w.data e (Subset.refl _)).trans
      ((mul_le_mul_of_nonneg_left weak nn).trans sh.small))
  by_cases low : (e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2)
  · exact a.trans ((amount_weak w.data e (Subset.refl _)).trans (low.trans sh.weak))
  have z : recent B u r.p e := ⟨iso,lt_of_not_ge low⟩
  exact (recent_first w.data z hx.time (hx.near z)).trans sh.late

theorem either_time (cal : Calibration B) (u : Settings)
    (sl : Slots r Λ d) (fine : r.p.nu < u.ψ/10^8) (hl : l ≤ r.g) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} (_ : Lane cal u r Λ d M l P)
      (e : LocalEdge P) (x : ℝ), Allowed B u r l d M e x → ¬ matched B u (Scales.params r l) e →
      let price := ε*(n:ℝ)^(-(Scales.params r l).chi/2)
      moment e (Icc 0 P.t₁) (pin x) ≤ price ∧
      moment e (Icc 0 P.t₁) (pin (median B u e)) ≤ price := by
  have q : d < (Scales.params r l).nu/100000 :=
    sl.sizes.2.1.trans_le (div_le_div_of_nonneg_right
      (sl.sizes.le (hl.trans (Nat.le_succ _)) le_rfl) (by norm_num))
  have c := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [c.eventually (sharp cal u sl.sizes.1 (Scales.params r l) q
    ((smaller r l).trans fine.le)), c.eventually (savings (Scales.params r l) he)]
    with n sh v P a e x hx off
  rw [←a.data.size] at sh
  have y : target (Scales.params r l) P.N ≤ ε*(n:ℝ)^(-(Scales.params r l).chi/2) := by
    rw [a.data.size]
    exact v
  exact ⟨(decay a sh hx off).trans y,(decay a sh (a.by_median hx.outside) off).trans y⟩

end
end CoulombR12.PinDetails
