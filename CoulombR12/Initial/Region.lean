import CoulombR12.Initial.Core
import CoulombR12.Launch.Independent

/-! One deterministic Borel set of eligible initial phases for every n.
The same set works for all labels, with the full original product law. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable (F) (S : Threshold W (law F.extended))

def extent (F : FlowData a T) (c : ℝ) :=
  max (domainSize F.toDensity (F.c₀+c)) (domainSize F.toDensity (domainSize F.toDensity (F.c₀+c)))

structure Region (c : ℝ) (n : ℕ) (J : Set PhasePoint) : Prop where
  meas : MeasurableSet J
  sub : J ⊆ inner F S n
  good : ∀ z ∈ J, Parent F (inner F S n) (outer F S c n) (F.c₀+c) (extent F c) 1 n z

def discount (n : ℕ) := (n:ℝ)^(-(0.01:ℝ))

theorem domain_nonneg (cp : 0 < c) : 0 ≤ extent F c :=
  (domain_pos _ (ends F) (show 0 ≤ F.c₀+c by linarith [F.hc₀])).le.trans (le_max_left ..)

theorem single_region (h : returnCondition W F.toDensity) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∀ᶠ n : ℕ in atTop, ∃ J : Set PhasePoint, Region F S c n J ∧
      (samples F.extended (Fin n)).real {y | (∀ i, y i ∈ inner F S n) ∧ ¬ ∀ i, y i ∈ J}
        ≤ discount n := by
  have ln : 0 ≤ F.c₀+c := by linarith [F.hc₀]
  have dp := domain_nonneg F cp
  obtain ⟨C,_,w⟩ := LaunchTest.weighted (ends F) ln dp (half_pos (lag_pos F)) h S 1
  filter_upwards [w,LaunchTest.bin_scale 100,LaunchTest.iid_scale 100 (F.cf*C) (by norm_num),
    probe_fits F S cp,eventually_gt_atTop 0] with n a b g r hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp := probe_pos np
  have ran := outer_range F S cp n
  have safe : ∀ z ∈ outer F S c n, S.s n/2 ≤ W.Γ z := by rw [outer_eq]; exact buf n
  have fit : probe n ≤ (n:ℝ)^(-(0.000004:ℝ)) := by
    simpa only [probe,LaunchTest.fine,sub_zero,mul_one] using b 0 (by norm_num)
  obtain ⟨E,m,v,x,e⟩ := a _ ran safe _ pp fit
  refine ⟨inner F S n \ E,⟨(inner_compact F S n).measurableSet.diff m,sdiff_subset,?_⟩,?_⟩
  · rintro z ⟨hz,u⟩
    have y := (mem_closedBall_zero_iff.mp (inner_bound F S n hz)).trans
      (le_add_of_nonneg_right cp.le)
    exact ⟨ran,r,independent_good _ (ends F) y (le_max_left ..) (le_max_right ..) dp pp.le le_rfl,
      (e z y u).le⟩
  · let := F.prob
    rw [iid_eq]
    refine le_trans (b:=(CoulombR3.Section4.Main.iid (F.f 0) n).real (LaunchTest.someLabel E n))
      (measureReal_mono ?_) ((LaunchTest.someLabel_cost F.toDensity (ends F) m v n).trans
        (le_trans ?_ g))
    · rintro y ⟨u,t⟩
      exact by_contra fun d => t fun i => ⟨u i,fun l => d (mem_iUnion.mpr ⟨i,l⟩)⟩
    · rw [mul_assoc F.cf]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x F.hcf.le) np.le

theorem regions (h : returnCondition W F.toDensity) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∃ J : ℕ → Set PhasePoint, (∀ᶠ n in atTop, Region F S c n (J n)) ∧
      High F.extended (fun n y => ∀ i, y i ∈ J n) := by
  let P (n : ℕ) (J : Set PhasePoint) := Region F S c n J ∧
    (samples F.extended (Fin n)).real {y | (∀ i, y i ∈ inner F S n) ∧ ¬ ∀ i, y i ∈ J}
        ≤ discount n
  let J (n : ℕ) := if t : ∃ J, P n J then t.choose else ∅
  have u : ∀ᶠ n in atTop, P n (J n) := by
    filter_upwards [single_region F S h cp buf] with n a
    have ex : ∃ J, P n J := a
    simpa only [J,dite_eq_left ex] using ex.choose_spec
  have aux : High F.extended (fun n y => (∀ i, y i ∈ inner F S n) → ∀ i, y i ∈ J n) := by
    apply High.realBound (Decay.unit (show (0:ℝ)<0.01 by norm_num))
    filter_upwards [u] with n t
    simpa only [not_imp,discount] using t.2
  exact ⟨J,u.mono (fun _ t => t.1),((all_inner F S).both aux).mono
    (Eventually.of_forall fun _ _ e => e.2 e.1)⟩
end
end CoulombR12.Initial
