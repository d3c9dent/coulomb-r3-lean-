import CoulombR12.Returns.Duration

/-! A uniform one-branch estimate at arbitrary relative speed.
This gives the 3/8 exponent in (weights:elasticapp), then the exponent
1/3 at polynomial tolerances, under the original preimage test. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
variable {T R d p c b k : ℝ} {P : Density T} {W : Weights} {μ : Measure PhasePoint}

theorem any_out (h : returnCondition W P) (hT : 0 ≤ T) (hR : 0 < R) (hd : 0 < d) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ c p : ℝ, 0 < c → 0 < p → 8*p < 1 →
      (seeds T R).real (outgoing P W R d c p) ≤ C * (c⁻¹)^k * p^(3/8:ℝ) := by
  obtain ⟨k,C,hk,hC,e⟩ := weights_out h hR (half_pos hd)
  have L := duration_pos P hT hR hd
  refine ⟨k,C*2^(11/8:ℝ)/duration P R d,hk,by positivity,?_⟩
  intro c p hc hp h₁
  have v := (outgoing_duration P W hT hR hd hp (by linarith)).trans
    (e c (2*p) hc (by positivity) (by linarith))
  apply le_of_mul_le_mul_left _ (mul_pos L hp)
  apply v.trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,
    show (11/8:ℝ)=3/8+1 by norm_num,Real.rpow_add_one hp.ne']
  field_simp

/-- The outgoing lower threshold includes a factor 1/2 for perturbations. -/
def cutoff (S : Threshold W μ) (c b : ℝ) (n : ℕ) := c * (S.s n / 2)^b / 2

theorem cutoff_pos (S : Threshold W μ) (hc : 0 < c) (b : ℝ) (n : ℕ) :
    0 < cutoff S c b n := by
  have := S.pos n
  unfold cutoff
  positivity

theorem cutoff_cost (S : Threshold W μ) (hc : 0 < c) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    Subpower (fun n => (cutoff S c b n)⁻¹ ^ k) := by
  have a := S.cost (by norm_num : (0:ℝ) ≤ 2) hb
  have m := (Subpower.const (2/c)).mul a (fun n => by have := S.pos n; positivity)
  have g : (fun n => (cutoff S c b n)⁻¹) = fun n => (2/c) * (2 / S.s n)^b := by
    funext n
    unfold cutoff
    rw [inv_div,div_mul_eq_div_div,div_eq_mul_inv _ ((S.s n/2)^b),← Real.inv_rpow
      (half_pos (S.pos n)).le,inv_div]
  have j := m.rpow (fun n => by have := S.pos n; positivity) hk
  simp_rw [fun n => (congrFun g n).symm] at j
  exact j

theorem weights_elasticapp (h : returnCondition W P) (S : Threshold W μ)
    (hT : 0 ≤ T) (hR : 0 < R) (hd : 0 < d) (hc : 0 < c) (hb : 1 ≤ b) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (n:ℝ)^(-α) →
    (seeds T R).real (outgoing P W R d (cutoff S c b n) p) ≤ p^(1/3:ℝ) := by
  obtain ⟨k,C,hk,hC,e⟩ := any_out h hT hR hd
  have a := cutoff_cost S hc (zero_le_one.trans hb) (zero_le_one.trans hk)
  have u := (Subpower.const C).mul a
    (fun n => by have := cutoff_pos S hc b n; positivity)
  have l := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [l.eventually (eventually_gt_atTop 8),
    u (α/24) (by positivity),eventually_gt_atTop 0] with n g v hn p hp hu
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  change 8 < (n:ℝ)^α at g
  have m : 8 * p < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8))
    rw [Real.rpow_neg np.le,←div_eq_mul_inv,div_lt_one (by positivity)]
    exact g
  have r : (n:ℝ)^(α/24) ≤ p^(-(1/24):ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow_of_nonpos hp hu (by norm_num : -(1/24:ℝ) ≤ 0))
    rw [←Real.rpow_mul np.le,show -α * -(1/24)=α/24 by ring]
  refine (e _ _ (cutoff_pos S hc b n) hp m).trans
    ((mul_le_mul_of_nonneg_right (v.trans r) (by positivity : 0 ≤ p^(3/8:ℝ))).trans_eq ?_)
  rw [←Real.rpow_add hp,show -(1/24:ℝ)+3/8=1/3 by norm_num]

def admitted (P : Density T) (S : Threshold W μ) (R d p : ℝ) (n : ℕ) :=
  visits P R d p ∩ {z | ‖z.1.2‖ ≤ R ∧ ∃ v w : R3, ‖v‖ ≤ R ∧ ‖w‖ ≤ R ∧
    scattering v w z.2.1 z.2.2 ∧ S.s n/2 ≤ W.θ (pre P z.1 v) ∧
    S.s n/2 ≤ W.θ (pre P z.1 w)}

/-- The input velocities are existential. The bound integrates the two outgoing
velocities, including both possible orders of the good branch. -/
theorem elastic_volume (h : Hypotheses W P) (S : Threshold W μ)
    (hT : 0 ≤ T) (hR : 0 < R) (hd : 0 < d) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (n:ℝ)^(-α) →
      (seeds T R).real (admitted P S R d p n) ≤ p^(1/3:ℝ) := by
  obtain ⟨c,b,hc,hb,t⟩ := branch h.elastic hR
  filter_upwards [weights_elasticapp h.returns S hT hR hd hc hb ha] with n v p hp u
  refine le_trans (measureReal_mono ?_) (v p hp u)
  rintro z ⟨g,hx,v,w,hv,hw,e,a,f⟩
  have q := t _ g.1 _ v w _ _ hx hv hw g.2.1 g.2.2.1 e _ (half_pos (S.pos n)) a f
  exact ⟨g,(half_le_self (by have := S.pos n; positivity)).trans q⟩

end Returns
end
end CoulombR12
