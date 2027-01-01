import CoulombR12.Exceptional.Theorem

/-! Uniform exceptional-launch theorem at all polynomially small radii.
The exponent k in (W) is chosen before N or the individual scale. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

theorem at_scale {G : ℝ → Prop} (h : ∀ᶠ p : ℝ in 𝓝[>] 0, G p) (ap : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-a) → G p := by
  obtain ⟨b,hb,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have e := (tendsto_rpow_neg_atTop ap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [e.eventually_lt_const (show 0 < b from hb)] with N i p pp up
  exact s ⟨pp,up.trans_lt i⟩

lemma width_pos (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) : 0 < width P R D := by
  have := P.m_nonneg
  unfold width
  positivity

theorem weighted_total (tn : 0 ≤ T) (rn : 0 < R) (dn : 0 ≤ D)
    (dp : 0 < d) (h : returnCondition W P) (S : Threshold W μ) (ap : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ K : Set PhasePoint, (∀ z ∈ K, S.s N / 2 ≤ W.Γ z) →
      ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-a) →
      TotalBound P K R d D p ((2*width P R D)^(2.999:ℝ)) := by
  let c := 2*width P R D
  have cp : 0 < c := mul_pos (by norm_num) (width_pos P tn rn.le dn)
  have y := power_scale h S rn (half_pos dp) (show (0:ℝ) < 0.001 by norm_num) (half_pos ap)
  filter_upwards [y,(Subpower.const c) _ (half_pos ap),eventually_gt_atTop 0] with N i b up K g p pp e
  have np : 0 < (N:ℝ) := by exact_mod_cast up
  have x : c*p ≤ (N:ℝ)^(-(a/2)) := by
    refine (mul_le_mul b e pp.le (by positivity)).trans_eq ?_
    rw [←Real.rpow_add np,show a/2+(-a) = -(a/2) by ring]
  have z := i K g _ (mul_pos cp pp) x
  rw [show (3:ℝ)-0.001 = 2.999 by norm_num,Real.mul_rpow cp.le pp.le] at z
  unfold TotalBound radius
  rw [←mul_assoc]
  exact z

theorem weighted_exceptional (tn : 0 ≤ T) (ln : 0 ≤ L) (dn : 0 ≤ D)
    (dp : 0 < d) (h : returnCondition W P) (S : Threshold W μ) (ap : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K : Set PhasePoint,
      IsClosed K → (∀ z ∈ K, ‖z‖ ≤ L) → (∀ z ∈ K, S.s N / 2 ≤ W.Γ z) →
      ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-a) → ExceptionalBound P K L d D p C n := by
  have r := domain_pos P tn ln
  have y := weighted_total tn r dn dp h S ap
  have u := width_pos P tn r.le dn
  obtain ⟨C,c,e⟩ := exceptional_launches P tn ln dn dp
    (show 0 ≤ (2*width P (domainSize P L) D)^(2.999:ℝ) by positivity) n
  refine ⟨C,c,?_⟩
  filter_upwards [y,at_scale e ap] with N q g K k w t p pp s
  exact g p pp s K k w (q K t p pp s)

end Exceptional
end
end CoulombR12
