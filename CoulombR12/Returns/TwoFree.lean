import CoulombR12.Returns.Persistence

/-! The two-ball estimate in phase volume. All constants in the loss are
chosen before N, and the set of admissible histories may be arbitrary. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
namespace Chart
open CoulombR12.Units (domain domain_meas tests_domain)
variable {B D : ℝ} {n : ℕ}
attribute [local irreducible] Force.go

variable {Q : ℝ} {H G : Force T}

theorem record_duration (m : IsCompact K) (qp : 0 < Q) (hp : 0 < p) (hq : 0 < q)
    (up : p ≤ D*Q) (uq : q ≤ D*Q) (dp : 0 < d) (bp : 0 < D) :
    let c := min (d/(4*D)) (1:ℝ)
    volume (encounters P H G K R d p q Q) ≠ ⊤ ∧
    (c*p/Q) * (c*q/Q) * volume.real (encounters P H G K R d p q Q) ≤
      volume.real (record P H G K R (d/2) (3*p) (2*q)) := by
  obtain ⟨p₀,_,_⟩ := persistence_window qp hp up dp bp
  obtain ⟨q₀,_,_⟩ := persistence_window qp hq uq dp bp
  apply occupancy_cost (ν:=volume) (ν₀:=volume) (record_meas P H G m.measurableSet R (d/2) (3*p) (2*q))
    (record_finite P H G m.measurableSet R (d/2) (3*p) (2*q)) (mul_pos p₀ q₀)
  intro z hz
  obtain ⟨a,b,x,y,h₁,h₂,g⟩ := rectangle P H G z qp hp hq up uq dp bp hz
  have i : Icc a b ×ˢ Icc x y ⊆ Prod.mk z ⁻¹' record P H G K R (d/2) (3*p) (2*q) := g
  have f : Prod.mk z ⁻¹' record P H G K R (d/2) (3*p) (2*q) ⊆ Icc 0 T ×ˢ Icc 0 T := by
    intro t ht
    exact ⟨ht.2.2.1.2.1.1,ht.2.2.1.2.2⟩
  have bnd := (measure_mono (μ:=volume) f).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  refine le_trans ?_ (measureReal_mono i bnd.ne)
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc]
  exact mul_le_mul (h₁.trans (le_max_left ..)) (h₂.trans (le_max_left ..)) q₀.le
    (le_max_right ..)

def multiplier (H : Force T) (q : ℝ) := (1+H.cost/q)^((3:ℝ)/2)
theorem multiplier_pos (H : Force T) (hq : 0 < q) : 0 < multiplier H q := by
  unfold multiplier
  have h := H.cost_nn
  positivity

theorem multiplier_le (H : Force T) (hq : 0 < q) : multiplier H (2*q) ≤ multiplier H q := by
  have h := H.cost_nn
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left h hq (by linarith))

lemma divide_durations {J L M x r : ℝ} (qp : 0 < Q) (hp : 0 < p) (hq : 0 < q)
    (cp : 0 < c) (mp : 0 ≤ M)
    (a : c*p/Q * (c*q/Q) * x ≤ (3*p)^3*J*(L*(2*q)^3*M))
    (b : 216*J/c^2 * L ≤ r) : x ≤ r*Q^2*p^2*q^2*M := by
  have t : x ≤ 216*J/c^2 * L*Q^2*p^2*q^2*M := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < c*p/Q * (c*q/Q))
    exact a.trans_eq (by field_simp;ring)
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) mp)

/-- Equation (integral:twofree), with one force of prescribed total impulse.
R bounds the reference phase and the other velocity. Q bounds relative speed. -/
theorem two_visits (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 < D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), IsCompact K → Buffered S c n K →
    ∀ (H : Force T) (p q Q : ℝ), 0 < Q → Q ≤ D → 0 < p → p ≤ D*Q →
      (n:ℝ)^(-B) ≤ q → q ≤ D*Q →
    volume (encounters P H 0 K R d p q Q) ≠ ⊤ ∧
    volume.real (encounters P H 0 K R d p q Q) ≤
        (n:ℝ)^η * Q^2*p^2*q^2*multiplier H q := by
  let l := min (d/(4*D)) (1:ℝ)
  have lp : 0 < l := by unfold l; positivity
  have j := Overlap.unit_pos
  filter_upwards [one_extra_dates h S hR (half_pos hd) (show 0 ≤ 3*(D*D) by positivity)
    (half_pos he) hB hc,absorb_constant (216*unitBallVolumeR3/l^2) he,eventually_gt_atTop 0]
    with n g a np K m u H p q Q qp qu pp pu ql qh
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have q₀ := (Real.rpow_pos_of_pos hn _).trans_le ql
  have t := record_duration (P:=P) (R:=R) (H:=H) (G:=0) m qp pp q₀ pu qh hd hD
  refine ⟨t.1,?_⟩
  have z := g K m u H (3*p) (2*q) (by positivity)
    (mul_le_mul_of_nonneg_left (pu.trans (mul_le_mul_of_nonneg_left qu hD.le)) (by norm_num))
    (ql.trans (by linarith))
  refine divide_durations qp pp q₀ lp (multiplier_pos H q₀).le
    (t.2.trans (z.trans ?_)) a
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (multiplier_le H q₀) (by positivity)) (by positivity)

theorem two_free (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 < D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), IsCompact K → Buffered S c n K →
    ∀ (p q Q : ℝ), 0 < Q → Q ≤ D → 0 < p → p ≤ D*Q →
      (n:ℝ)^(-B) ≤ q → q ≤ D*Q →
    volume.real (encounters P 0 0 K R d p q Q) ≤ (n:ℝ)^η * Q^2*p^2*q^2 := by
  filter_upwards [two_visits h S hR hd hD he hB hc] with n g K m u p q Q qp qu pp pu ql qh
  simpa [multiplier] using (g K m u 0 p q Q qp qu pp pu ql qh).2

end Chart

end Returns
end
end CoulombR12
