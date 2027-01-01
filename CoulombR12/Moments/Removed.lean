import CoulombR12.Moments.Forest
import CoulombR3.Section3.MomentRemoved

/-! Lemma l:pinmoments (b), including the low-height outer-quantile exception. The minimal mixed moment uses the first and largest exponent in the list. -/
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

open CoulombR3.Section3.PinMoment (regularAt left right)

abbrev Comparison (cal : Calibration B) (u : Settings) (r : Coordinates.Range) (n : ℕ) :=
  Mixed.Ready r.p u.A (bulkTraceConst B r.β) u.ψ cal.c (Mixed.Inputs.size cal) 2 n

theorem comparison (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (fine : Mixed.Fine r.p u.ψ) :
    ∀ᶠ n : ℕ in atTop, Comparison cal u r n :=
  tendsto_natCast_atTop_atTop.eventually (Mixed.ready r.p fine u.ap (bulkTraceConst_pos B r.β)
    cal.cp (Mixed.Inputs.size_one cal) (by norm_num : (0:ℝ) ≤ 2))

namespace Lane
include w

theorem unmarked (h : Graph.total B u e P.t₁ ≤ P.N^r.p.nu) : ¬marked B u.ψ e := by
  intro tag
  have f : r.p.nu < inflation B u.ψ := by
    have a : 1 ≤ (count B.T (cell B.T B.L0) : ℝ)+1 := le_add_of_nonneg_left (by positivity)
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ 100 by norm_num)) (show 0 ≤ 100*u.ψ by positivity [u.pp])
    unfold inflation
    linarith [w.tiny,u.pp]
  rw [Graph.total,ite_eq_left tag,Graph.budget] at h
  exact (Real.rpow_lt_rpow_of_exponent_lt (by linarith [w.data.setup.n₃] : 1 < P.N) f).not_ge
    ((le_div_self (by positivity [P.hN]) (w.data.setup.pos e) (min_le_left ..)).trans h)

theorem back (h : Graph.total B u e P.t₁ ≤ P.N^b) :
    Dates.mass B u e ≤ P.N^b := (w.data.setup.physical w.data.test _).trans h

end Lane

include w w'

theorem regular (c : Comparison cal u r n) (hb : b ≤ r.p.nu)
    (x : Graph.total B u e P.t₁ ≤ P.N^b) (y : Graph.total B u e' Q.t₁ ≤ Q.N^b) :
    regularAt r.p e e' := by
  have a := x.trans (Real.rpow_le_rpow_of_exponent_le w.data.jump.one hb)
  have b := y.trans (Real.rpow_le_rpow_of_exponent_le w'.data.jump.one hb)
  have i := w.data.prepared.classify e (w.unmarked a)
  have j := w'.data.prepared.classify e' (w'.unmarked b)
  have s := w.data.prepared.small e (w.back a)
  have t := w'.data.prepared.small e' (w'.back b)
  rw [w.data.size] at i s
  rw [w'.data.size] at j t
  have v := c.unrelated (min_le_left P.t₁ Q.t₁) (min_le_right P.t₁ Q.t₁)
    (le_min w.data.date.le w'.data.date.le) i j s t
  unfold regularAt LocalTestParams.chi
  rw [show -(r.p.nu / 1000 / 5) = -r.p.nu / 5000 by ring]
  exact v

theorem outer_charge (x : Isolated B e u.ε) (y : Isolated B e' u.ε)
    (a : primary e ≤ P.N^(-u.ψ/100)) (b : primary e' ≤ Q.N^(-u.ψ/100)) :
    charge e e' (common P Q) ≤ 4*cal.K3*(n:ℝ)^(-u.ψ/100) := by
  have s := (amount_mono w.data.setup.h0 (left (Q:=Q)) (Subset.refl _)).trans (w.low x a)
  have t := (amount_mono w'.data.setup.h0 (right (P:=P)) (Subset.refl _)).trans (w'.low y b)
  rw [w.data.size] at s
  rw [w'.data.size] at t
  exact ((together w w').charge_le e e' measurableSet_Icc (Subset.refl _)).trans (by linarith)

theorem removed (c : Comparison cal u r n) (hb : b ≤ r.p.nu) (e : LocalEdge P) (e' : LocalEdge Q) :
    (Graph.total B u e P.t₁ ≤ P.N^(-a) → Graph.total B u e' Q.t₁ ≤ Q.N^(-a) →
      charge e e' (common P Q) ≤ 4*u.A*Real.log n*(n:ℝ)^(-a)) ∧
    (Graph.total B u e P.t₁ ≤ P.N^b → Graph.total B u e' Q.t₁ ≤ Q.N^b →
      charge e e' (common P Q) ≤ 4*u.A*Real.log n*(n:ℝ)^b ∧ regularAt r.p e e') ∧
    ((e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2) → (e'.dStar u.Tbar).real univ ≤ Q.N^(-r.p.a/2) →
      charge e e' (common P Q) ≤ 4*(n:ℝ)^(-r.p.a/2)) ∧
    (Isolated B e u.ε → Isolated B e' u.ε → primary e ≤ P.N^(-u.ψ/100) →
      primary e' ≤ Q.N^(-u.ψ/100) → charge e e' (common P Q) ≤ 4*cal.K3*(n:ℝ)^(-u.ψ/100)) :=
  ⟨fun x y => pair_charge w w' (w.back x) (w'.back y),
   fun x y => ⟨pair_charge w w' (w.back x) (w'.back y),regular w w' c hb x y⟩,
   prescribed_charge w w',outer_charge w w'⟩

end
end CoulombR12.Moments
