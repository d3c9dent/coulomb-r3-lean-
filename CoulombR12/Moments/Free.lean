import CoulombR12.Moments.Extra

/-! Lower bounds for D-star exclude every hard, separately marked or angularly matched free measurement. -/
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

open CoulombR3.Section3.PinMoment (left right label_sum touching)


def absoluteCost (cal : Calibration B) :=
  min ((8 * cal.C ^ 3)⁻¹) ((4 * cal.C ^ 2 * cal.Cq)⁻¹)

lemma cost_pos (cal : Calibration B) : 0 < absoluteCost cal := by
  unfold absoluteCost
  positivity [cal.Cp,zero_lt_one.trans_le cal.cq]

lemma singular_mass (a : cal.Applies e) (u : Settings) :
    absoluteCost cal * primary e ≤ (e.dStar u.Tbar).real univ := by
  obtain ⟨F,q,_,c,cq,_⟩ := a
  have m := (F.DStar_mass u.tp).1
  rw [c,cq,F.peak_eq,q] at m
  exact m

lemma main_mass (a : cal.Applies e) (q₀ : P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale)
    (np : 1 ≤ P.N) (h : P.N^(-p.chi) ≤ angle e) :
    1 ≤ primary e := by
  obtain ⟨F,q,_⟩ := a
  have t := angular_amp p np q₀ h
  rw [from_weight F q,←q,←F.Dscale_eq,F.peak_eq,q] at t
  exact t

include w in
lemma hard_mass (e : LocalEdge P) (h : P.N^(7/10:ℝ) < Dates.mass B u e) :
    absoluteCost cal ≤ (e.dStar u.Tbar).real univ := by
  have iso := w.data.actual.large e
    ((Real.rpow_le_rpow_of_exponent_le w.data.jump.one (by have c := r.p.hlam_lt; norm_num at c; linarith)).trans h.le)
  have a := w.data.cert e iso
  have c := singular_mass a u
  obtain ⟨F,q,_⟩ := a
  have up : Dates.mass B u e ≤ Dates.cost cal u * Real.log P.N * F.Wscale := by
    rw [Profile.Wscale,q]
    exact mass_upper u w.data.setup.n₃ (w.data.cert e iso)
  have v := (Real.one_le_rpow w.data.jump.one (by norm_num : (0:ℝ) ≤ 4/15)).trans
    (strong_amp P.hN (w.data.setup.pos e) (w.data.floor e)
      (h.le.trans up) w.changes.growth F.Wscale_pos)
  rw [←q,←F.Dscale_eq,F.peak_eq,q] at v
  exact (le_mul_of_one_le_right (cost_pos cal).le v).trans c

include w in
lemma extra (op : OpenEdge B u (Scales.params r l) e) (ht : x ∈ domain u e)
    (small : (e.dStar u.Tbar).real univ ≤ threshold (Scales.params r l) P.N)
    (low : (e.dStar u.Tbar).real univ < absoluteCost cal) :
    ExtraDate B u r l e x ∧ Dates.mass B u e ≤ P.N^(7/10:ℝ) := by
  have no (h : Isolated B e u.ε) : ¬ 1 ≤ primary e :=
    fun v => low.not_ge ((le_mul_of_one_le_right (cost_pos cal).le v).trans
      (singular_mass (w.data.cert e h) u))
  refine ⟨⟨ht,fun tag => no (w.data.marks _ tag) ?_,fun m => no m.1 ?_,small⟩,
    le_of_not_gt fun h => low.not_ge (hard_mass w e h)⟩
  · exact (Real.one_le_rpow w.data.jump.one
      (by positivity [(Scales.params r l).hnu_pos] : 0 ≤ 4*(Scales.params r l).nu)).trans
      (op tag).height.le
  exact main_mass (w.data.cert _ m.1) (w.fast op) w.data.jump.one m.2

end
end CoulombR12.Moments
