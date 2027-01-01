import CoulombR12.Moments.Peak

/-! Projected median, weak mass and recent-window first moment under the physical law. -/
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
variable (s : Ready cal u r.p Λ d M P)

def median (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  edgeQ e B.T u.Tbar u.A P.t₁ (1/2)

include s

lemma valid_pin (hx : x ∈ domain u e) : pin x ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,max_le hx.2 s.date.le⟩

lemma unit (hx : x ∈ Icc 0 P.t₁) (hy : y ∈ Icc 0 P.t₁) : |x-y| ≤ 1 := by
  rw [abs_le]
  have v := s.stop.trans B.hT_le_one
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma median_mem (e : LocalEdge P) :
    median B u e ∈ domain u e ∧ median B u e ∈ Dates.middle B u e ∧
      median B u e ∈ core B u e (1/10) (9/10) := by
  have h := s.setup.omega B u e
  have m := h.mono P.t₁
  exact ⟨(h.spec P.t₁ (1/2)).1,
    ⟨m (by norm_num : (1/4:ℝ) ≤ 1/2),m (by norm_num : (1/2:ℝ) ≤ 3/4)⟩,
    m (by norm_num : (1/10:ℝ) ≤ 1/2),m (by norm_num : (1/2:ℝ) ≤ 9/10)⟩

lemma amount_bound (e : LocalEdge P) (sub : E ⊆ Icc 0 P.t₁) :
    amount e E ≤ u.A*Real.log P.N*Dates.mass B u e :=
  Repeat.mass_weight e s.setup.h0 u.ap B.hT s.setup.n₃ MeasurableSet.univ sub (subset_univ _)

lemma amount_weak (e : LocalEdge P) (sub : E ⊆ Icc 0 P.t₁) :
    amount e E ≤ (e.dStar u.Tbar).real univ :=
  (amount_mono s.setup.h0 sub (Subset.refl _)).trans (Repeat.mass_weak e s.setup.h0 u.tp)

theorem recent_first (h : recent B u r.p e) (hx : x ∈ domain u e)
    (near : x ∈ neighbourhood B u e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ recentBudget P.N u.A r.p.sigma := by
  have hh := (((s.actual.classes e).resolve_left h.1).resolve_left h.2.not_ge).1
  let E := Icc (0:ℝ) P.t₁
  let W := neighbourhood B u e
  have mw : MeasurableSet W := measurableSet_Icc
  have cost : 0 ≤ u.A * Real.log P.N := mul_nonneg u.ap.le (log_pos_of_three_le s.setup.n₃).le
  have init := (amount_bound s e (show E ∩ W ⊆ _ from inter_subset_left)).trans
    (mul_le_mul_of_nonneg_left hh cost)
  have tail : amount e (E \ W) ≤ u.A*Real.log P.N*P.N^(-(1/1000:ℝ)) := by
    apply le_trans (Repeat.mass_weight e s.setup.h0 u.ap B.hT s.setup.n₃ mw.compl
      (show E \ W ⊆ _ from sdiff_subset) (Tbar:=u.Tbar) (fun _ h => h.2))
    exact mul_le_mul_of_nonneg_left (s.close e h).bound cost
  have rad : 0 < P.N^(-(3/100:ℝ)) := Real.rpow_pos_of_pos P.hN _
  unfold moment PinMoment.first recentBudget
  rw [← integral_inter_add_sdiff mw (first_int e s.setup.h0 (Subset.refl _) (pin x))]
  apply add_le_add
  · refine (first_bound e s.setup.h0 (measurableSet_Icc.inter mw) inter_subset_left
      (b:=2*P.N^(-(3/100:ℝ))) ?_).trans (mul_le_mul_of_nonneg_left init (by positivity))
    intro v hv
    rw [abs_sub_comm]
    refine (projected _ _ hv.1.1).trans ?_
    rw [abs_le]
    constructor <;> linarith [hv.2.1,hv.2.2,near.1,near.2]
  refine (first_bound e s.setup.h0 (measurableSet_Icc.diff mw) sdiff_subset
    (b:=1) (fun _ hv => unit s hv.1 (valid_pin s hx))).trans ?_
  simpa only [one_mul] using tail

end
end CoulombR12.Moments
