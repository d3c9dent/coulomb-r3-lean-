import CoulombR12.Moments.Free

/-! Uniform estimates for both exponents allowed in the variation after p:vol. -/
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


def Minor (r : Coordinates.Range) (u : Settings) (e : LocalEdge P) :=
  (e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2) ∨
    (e.dStar u.Tbar).real univ ≤ P.N^(-u.ψ/200)

def Spare (r : Coordinates.Range) (cal : Calibration B) (u : Settings) (N : ℝ) :=
  ∀ (l : ℕ) (c : ℝ), c ≤ N^(-r.p.a/2) ∨ c ≤ N^(-u.ψ/200) →
    c ≤ threshold (Scales.params r l) N ∧ c < absoluteCost cal

theorem spare (cal : Calibration B) (u : Settings) (tiny : r.p.nu < u.ψ/10^8) :
    ∀ᶠ N : ℝ in atTop, Spare r cal u N := by
  have i : -r.p.a/2 < -r.p.chi/2 := by linarith [r.p.twelve_chi_le_five_a,r.p.chi_pos]
  have j : -u.ψ/200 < -r.p.chi/2 := by unfold LocalTestParams.chi; linarith [u.pp]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Repeat.power i (by norm_num : (0:ℝ) ≤ 4),
    Repeat.power j (by norm_num : (0:ℝ) ≤ 4),
    (tendsto_rpow_neg_atTop (half_pos r.p.chi_pos)).eventually (gt_mem_nhds (cost_pos cal))] with N np a b f l c y
  have y' : 4*c ≤ N^(-r.p.chi/2) := by rcases y with y|y <;> linarith
  refine ⟨?_,?_⟩
  · have v := Real.rpow_le_rpow_of_exponent_le np (show -r.p.chi/2 ≤ -(Scales.params r l).chi/2 by
      unfold LocalTestParams.chi; linarith [smaller r l])
    unfold threshold
    linarith
  have f' : N^(-r.p.chi/2) < absoluteCost cal := by rwa [neg_div]
  exact lt_of_le_of_lt (by linarith [Real.rpow_nonneg (zero_le_one.trans np) (-r.p.chi/2)]) f'

include w in
lemma supplementary (s : Spare r cal u P.N)
    (op : OpenEdge B u (Scales.params r l) e) (small : Minor r u e)
    (ht : x ∈ domain u e) :
    ExtraDate B u r l e x ∧ Dates.mass B u e ≤ P.N^(7/10:ℝ) :=
  extra w op ht (s l _ small).1 (s l _ small).2

end
end CoulombR12.Moments
