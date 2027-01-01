import CoulombR12.Returns.Cross

/-! A single outgoing Γ lower bound is sufficient. The second velocity
is integrated over the whole ball, independently of the transported support. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
open Overlap
variable {T R d p c k : ℝ} (W : Weights) (P : Density T)

def allFlights : Family Observation where
  domain := univ
  measurable := MeasurableSet.univ
  target a := pos P a.1 a.2
  map := (pos_cont P continuous_fst continuous_snd).measurable

def goodFlights (c : ℝ) : Family Observation where
  domain := {a | c ≤ W.Γ (pre P a.1.1 a.2)}
  measurable := measurableSet_le measurable_const
    (W.Γ_lip.continuous.comp (pre_cont P continuous_fst.fst continuous_snd)).measurable
  target a := pos P a.1 a.2
  map := (pos_cont P continuous_fst continuous_snd).measurable

def one (c p : ℝ) := hit P p ∩
  {a | c ≤ max (W.Γ (pre P a.1.1 a.2.1)) (W.Γ (pre P a.1.1 a.2.2))}

theorem one_meas (c p : ℝ) : MeasurableSet (one W P c p) :=
  (hit_closed ..).measurableSet.inter (measurableSet_le measurable_const
    ((W.Γ_lip.continuous.comp (pre_cont P continuous_fst.fst continuous_snd.fst)).max
      (W.Γ_lip.continuous.comp (pre_cont P continuous_fst.fst continuous_snd.snd))).measurable)

theorem one_sub (c p : ℝ) : one W P c p ⊆
    common (allFlights P) (goodFlights W P c) p ∪ common (goodFlights W P c) (allFlights P) p := by
  rintro a ⟨e,h⟩
  change c ≤ max (W.Γ (pre P a.1.1 a.2.1)) (W.Γ (pre P a.1.1 a.2.2)) at h
  rcases le_max_iff.mp h with u|v
  · exact Or.inr ⟨e,u,trivial⟩
  · exact Or.inl ⟨e,trivial,v⟩

theorem one_le (R d c : ℝ) (hp : 0 < p) :
    (tests T R d).real (one W P c p) ≤
      16 * Real.sqrt ((tests T R d).real univ * (tests T R d).real (both W P c (4*p))) := by
  let μ := tests T R d
  let F := allFlights P
  let G := goodFlights W P c
  have h : μ.real (common F G p) ≤
      8 * Real.sqrt (μ.real (common F F (4*p)) * μ.real (both W P c (4*p))) :=
    geometric_mean F G R p (away T R d) hp
  have e : μ.real (common F G p) = μ.real (common G F p) := swap F G R p (away T R d)
  refine (measureReal_mono (one_sub W P c p)).trans ((measureReal_union_le _ _).trans ?_)
  change μ.real (common F G p) + μ.real (common G F p) ≤ _
  rw [←e,←two_mul]
  have m := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ:=μ) (subset_univ (common F F (4*p))))
    (measureReal_nonneg (μ:=μ) (s:=both W P c (4*p))))
  change _ ≤ 16 * Real.sqrt (μ.real univ * μ.real (both W P c (4*p)))
  linarith

theorem sqrt_cost {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hc : 0 < c) (hp : 0 < p) (k : ℝ) :
    16 * Real.sqrt (M * (C * (c⁻¹)^(2*k) * (4*p)^(3-1/4:ℝ))) =
      16 * Real.sqrt (M*C*4^(11/4:ℝ)) * (c⁻¹)^k * p^(11/8:ℝ) := by
  rw [show (3-1/4:ℝ)=11/4 by norm_num,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hp.le]
  have a : (c⁻¹)^(2*k) = ((c⁻¹)^k)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ c⁻¹)]
    push_cast
    rw [mul_comm k]
  have b : p^(11/4:ℝ) = (p^(11/8:ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  rw [a,b,show M * (C * ((c⁻¹)^k)^2 * (4^(11/4:ℝ)*(p^(11/8:ℝ))^2)) =
      (M*C*4^(11/4:ℝ))*((c⁻¹)^k*p^(11/8:ℝ))^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  ring

variable {W P}

/-- Equation (weights:out). The constant and exponent are independent
of c, p and the relative speed of the two outgoing branches. -/
theorem weights_out (h : returnCondition W P) (hR : 0 < R) (hd : 0 < d) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ c p : ℝ, 0 < c → 0 < p → 4*p < 1 →
      (tests T R d).real (one W P c p) ≤ C * (c⁻¹)^k * p^(11/8:ℝ) := by
  obtain ⟨k,C,hk,hC,b⟩ := pair_bound h hR hd (show 0 < (1/4:ℝ) by norm_num)
  let M := (tests T R d).real univ
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨k,16 * Real.sqrt (M*C*4^(11/4:ℝ)),hk,by positivity,?_⟩
  intro c p hc hp hs
  rw [← sqrt_cost hM hC hc hp k]
  exact (one_le W P R d c hp).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (b c (4*p) hc (by positivity) hs) hM)) (by norm_num))

/-- A version of (E) with a threshold, retaining the full off-support quantifier. -/
theorem branch (h : elasticCondition W P) (hR : 0 < R) :
    ∃ c b : ℝ, 0 < c ∧ 1 ≤ b ∧ ∀ s ∈ Icc 0 T, ∀ x v w u u' : R3,
    ‖x‖ ≤ R → ‖v‖ ≤ R → ‖w‖ ≤ R → ‖u‖ ≤ R → ‖u'‖ ≤ R → scattering v w u u' →
    ∀ a : ℝ, 0 < a → a ≤ W.θ (pre P (s,x) v) → a ≤ W.θ (pre P (s,x) w) →
    c * a^b ≤ max (W.Γ (pre P (s,x) u)) (W.Γ (pre P (s,x) u')) := by
  obtain ⟨c,b,hc,hb,f⟩ := h R hR
  refine ⟨c,b,hc,hb,?_⟩
  intro s hs x v w u u' hx hv hw hu h' e a ha p q
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le (le_min p q)
    (zero_le_one.trans hb)) hc.le).trans (f s hs x v w u u' hx hv hw hu h' e)

end Returns
end
end CoulombR12
