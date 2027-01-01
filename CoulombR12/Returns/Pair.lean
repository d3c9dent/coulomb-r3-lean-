import CoulombR12.Returns.Neighborhood

/-! Extracting the unweighted return volume on a restricted set.
The comparison with (W) is uniform in the threshold and radius. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns

variable {T R d k r η c : ℝ} {W : Weights} {P : Density T}

/-- Both launch phases have Γ at least c. -/
def both (W : Weights) (P : Density T) (c r : ℝ) :=
  hit P r ∩ {a | c ≤ W.Γ (pre P a.1.1 a.2.1) ∧ c ≤ W.Γ (pre P a.1.1 a.2.2)}

theorem both_meas (W : Weights) (P : Density T) (c r : ℝ) :
    MeasurableSet (both W P c r) := by
  apply (hit_closed P r).measurableSet.inter
  have m := W.Γ_lip.continuous
  exact ((isClosed_le continuous_const (m.comp (pre_cont P continuous_fst.fst
    continuous_snd.fst))).inter (isClosed_le continuous_const (m.comp
      (pre_cont P continuous_fst.fst continuous_snd.snd)))).measurableSet

theorem remove_weight (W : Weights) (P : Density T) (R d r : ℝ)
    (hk : 0 ≤ k) (hc : 0 < c) :
    (tests T R d).real (both W P c r) ≤ (c⁻¹) ^ (2*k) * weighted W P R d k r := by
  let μ := tests T R d
  have hi := weight_integrable W P hk R d
  have lb : μ.real (both W P c r) * c ^ (2*k) ≤ weighted W P R d k r := by
    have t : (∫ _ in both W P c r, c ^ (2*k) ∂μ) ≤
        ∫ a in both W P c r, pairWeight W P k a ∂μ := by
      refine setIntegral_mono_on (integrable_const _) hi.integrableOn (both_meas ..) ?_
      rintro a ⟨_,u,v⟩
      rw [Real.rpow_mul hc.le,Real.rpow_two,sq]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul u v hc.le (W.Γ_nn _)) hk
    rw [setIntegral_const,smul_eq_mul] at t
    exact t.trans (setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall (weight_nn W P k)) inter_subset_left.eventuallySubset)
  rw [Real.inv_rpow hc.le,mul_comm _ (weighted ..),← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hc _)]
  exact lb

theorem pair_bound (h : returnCondition W P) (hR : 0 < R) (hd : 0 < d) (he : 0 < η) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
      (tests T R d).real (both W P c r) ≤ C * (c⁻¹) ^ (2*k) * r ^ (3-η) := by
  obtain ⟨k,C,hk,hC,b⟩ := h R d η hR hd he
  refine ⟨k,C,hk,hC,?_⟩
  intro c r hc hr hu
  apply (remove_weight W P R d r (zero_le_one.trans hk) hc).trans
  exact (mul_le_mul_of_nonneg_left (b r hr hu) (by positivity)).trans_eq (by ring)

def restricted (P : Density T) (K : Set PhasePoint) (r : ℝ) :=
  hit P r ∩ {a | pre P a.1.1 a.2.1 ∈ K ∧ pre P a.1.1 a.2.2 ∈ K}

theorem restricted_meas (P : Density T) {K : Set PhasePoint} (h : MeasurableSet K) (r : ℝ) :
    MeasurableSet (restricted P K r) := by
  apply (hit_closed P r).measurableSet.inter
  exact (h.preimage (pre_cont P continuous_fst.fst continuous_snd.fst).measurable).inter
    (h.preimage (pre_cont P continuous_fst.fst continuous_snd.snd).measurable)

theorem restricted_le {K : Set PhasePoint} (h : ∀ z ∈ K, c ≤ W.Γ z) (P : Density T) (R d r : ℝ) :
    (tests T R d).real (restricted P K r) ≤ (tests T R d).real (both W P c r) :=
  measureReal_mono fun _ a => ⟨a.1,h _ a.2.1,h _ a.2.2⟩

variable {μ : Measure PhasePoint}

/-- Equation (avg:pair) on every one of the chosen enlargements. -/
theorem avg_pair (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < η) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ (n : ℕ) (K : Set PhasePoint),
      (∀ z ∈ K, S.s n / 2 ≤ W.Γ z) → ∀ r : ℝ, 0 < r → r < 1 →
      (tests T R d).real (restricted P K r) ≤ C * (2 / S.s n) ^ (2*k) * r ^ (3-η) := by
  obtain ⟨k,C,hk,hC,b⟩ := pair_bound h hR hd he
  refine ⟨k,C,hk,hC,?_⟩
  intro n K hK r p q
  refine (restricted_le hK P R d r).trans ?_
  simpa only [inv_div] using b _ r (half_pos (S.pos n)) p q

/-- At any polynomially small scale, the inverse-threshold loss is absorbed
by splitting η before choosing the exponent k. -/
theorem power_scale (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < η) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), (∀ z ∈ K, S.s n / 2 ≤ W.Γ z) →
      ∀ r : ℝ, 0 < r → r ≤ (n:ℝ)^(-a) →
      (tests T R d).real (restricted P K r) ≤ r ^ (3-η) := by
  obtain ⟨k,C,hk,hC,b⟩ := avg_pair h S hR hd (half_pos he)
  have l := (Subpower.const C).mul (S.cost (by norm_num : (0:ℝ) ≤ 2)
    (show 0 ≤ 2*k by linarith)) (fun n => by have := S.pos n; positivity)
  filter_upwards [l _ (mul_pos ha (half_pos he)),eventually_gt_atTop 1] with n f hn K hK r hr hu
  have h₁ : 1 < (n:ℝ) := by exact_mod_cast hn
  have p := zero_lt_one.trans h₁
  have h₂ := Real.rpow_lt_one_of_one_lt_of_neg h₁ (neg_lt_zero.mpr ha)
  have e : (n:ℝ)^(a*(η/2)) ≤ r ^ (-(η/2)) := by
    apply le_trans _ (Real.rpow_le_rpow_of_nonpos hr hu (by linarith : -(η/2) ≤ 0))
    rw [←Real.rpow_mul p.le,neg_mul_neg]
  apply (b n K hK r hr (hu.trans_lt h₂)).trans
  refine (mul_le_mul_of_nonneg_right (f.trans e) (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [←Real.rpow_add hr,show -(η/2)+(3-η/2)=3-η by ring]

end Returns
end
end CoulombR12
