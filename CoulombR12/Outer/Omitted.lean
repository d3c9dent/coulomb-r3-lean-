import CoulombR12.Outer.Retain

/-! A single replacement time for the prescribed low-height deletion, uniformly after the path times are fixed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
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
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)

def fee (cal : Calibration B) (u : Settings) := min (share cal u) (1/25)
lemma fee_pos (cal : Calibration B) (u : Settings) : 0 < fee cal u :=
  lt_min (share_pos cal u) (by norm_num)

def far (B : VlasovBackground) (y : ℝ) :=
  {t | cell B.T B.L0/16 ≤ |t-y|}

theorem many (s : Ready cal u p Λ d M P) (cut : remove cal u e) (y : ℝ) :
    fee cal u / Real.log P.N^2 * Dates.mass B u e ≤ (physical B u e).real (far B y) := by
  have h := s.setup.omega B u e
  let _ := h.finite
  have mn : 0 ≤ Dates.mass B u e := measureReal_nonneg
  have l := one_le_pow₀ (one_lt_log_of_three_le s.setup.n₃).le (n:=2)
  obtain ⟨a,b,c⟩ := separated s cut.1 cut.2.2.1 cut.2.2.2
  by_cases m : inner B e 16 ⊆ far B y
  · apply le_trans _ (a.trans (measureReal_mono m))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left ..) (sq_nonneg _)) mn
  obtain ⟨t,ht,hu⟩ := Set.not_subset.mp m
  have sub : (inner B e 4)ᶜ ⊆ far B y := by
    intro v z
    have small : |t-y| < cell B.T B.L0/16 := lt_of_not_ge hu
    change cell B.T B.L0/16 ≤ |v-y|
    linarith only [small,c _ ht _ z,abs_sub_le t y v,abs_sub_comm y v,abs_nonneg (t-y)]
  apply le_trans _ (b.trans (measureReal_mono sub))
  rw [div_eq_inv_mul (Dates.mass B u e),←one_div]
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (fee_pos cal u).le l).trans (min_le_right ..)) mn

theorem afford (cal : Calibration B) (u : Settings) (dp : 0 < d) :
    ∀ᶠ N : ℝ in atTop, N^(-d) ≤ fee cal u / Real.log N^2 / 2 := by
  have f := fee_pos cal u
  filter_upwards [PinMoment.log_budget (neg_neg_of_pos dp) (by positivity : 0 ≤ 2/fee cal u) 2,
    eventually_ge_atTop (3:ℝ)] with N h hn
  have p := log_pos_of_three_le hn
  rw [Real.rpow_zero] at h
  field_simp at h ⊢
  linarith

def shift (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (d : ℝ)
    (e : LocalEdge P) (y : ℝ) := far B y \ excluded B u p d e

theorem replacement (s : Ready cal u p Λ d M P) (cut : remove cal u e)
    (small : P.N^(-d) ≤ fee cal u / Real.log P.N^2 / 2) (off : ¬marked B u.ψ e) (y : ℝ) :
    MeasurableSet (shift B u p d e y) ∧
    fee cal u / Real.log P.N^2 / 2 * Dates.mass B u e ≤ (physical B u e).real (shift B u p d e y) := by
  have m : MeasurableSet (far B y) :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  refine ⟨m.diff (excluded_meas s.setup ..),?_⟩
  have u₀ : far B y ⊆ shift B u p d e y ∪ excluded B u p d e :=
    fun _ h => (em _).symm.imp (fun q => ⟨h,q⟩) id
  let _ := (s.setup.omega B u e).finite
  have q := (many s cut y).trans ((measureReal_mono u₀).trans (measureReal_union_le _ _))
  have t := (s.toSchedule.loss off).trans (mul_le_mul_of_nonneg_right small measureReal_nonneg)
  linarith only [t,q]


end
end CoulombR12.Outer
