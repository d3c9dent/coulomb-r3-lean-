import CoulombR12.Hard.Pin

/-! Off the inner interval use a single radius floor. For nearby dates
this follows from passage:eq:pair. For all other dates use the two-date
test with one date fixed at the pin. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} (F : Profile S i j)


private theorem radius_near {N Q : ℝ} (n : 1 ≤ N) (q : 0 < Q) (b : Q⁻¹ ≤ N^(1/6:ℝ)) :
    N ^ (-(7/10:ℝ)) / Q ≤ Q * N ^ (-(1/4:ℝ)) := by
  have np := zero_lt_one.trans_le n
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr q).le b 2)
    (Real.rpow_nonneg np.le (-(7/10:ℝ)))
  conv_rhs at h => rw [← Real.rpow_natCast,← Real.rpow_mul np.le,← Real.rpow_add np]
  have e := h.trans (Real.rpow_le_rpow_of_exponent_le n (by norm_num :
    -(7/10:ℝ) + 1/6*(↑(2:ℕ):ℝ) ≤ -(1/4:ℝ)))
  rw [← div_le_iff₀' q]
  exact (le_of_eq (by ring)).trans e

private theorem radius_far {N Q r c G : ℝ} (n : 1 ≤ N) (q : 0 < Q)
    (b : Q⁻¹ ≤ N^(1/6:ℝ)) (rp : 0 < r) (cp : 0 < c) (gp : 0 < G)
    (l : c*G ≤ 1) (x : (N*r^2*Q)⁻¹ ≤ G^2) :
    c * (N ^ (-(7/10:ℝ)) / Q) ≤ r := by
  have np := zero_lt_one.trans_le n
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at x
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) rp.le
  apply (mul_le_mul_iff_right₀ (show 0 < G^2*N*Q by positivity)).mp
  calc
    _ = (c*G)^2 * ((N * (N ^ (-(7/10:ℝ)))^2) * Q⁻¹) := by field_simp
    _ ≤ 1 * ((N * (N ^ (-(7/10:ℝ)))^2) * N^(1/6:ℝ)) := by
      exact mul_le_mul (pow_le_one₀ (by positivity) l)
        (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity) zero_le_one
    _ ≤ 1 := by
      rw [one_mul,← Real.rpow_natCast,← Real.rpow_mul np.le]
      conv_lhs => lhs; lhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add np,← Real.rpow_add np]
      exact Real.rpow_le_one_of_one_le_of_nonpos n (by norm_num)
    _ ≤ _ := x.trans_eq (by ring)

theorem off_pin {a C₇ : ℝ} (ha : a ∈ Icc 0 S.t₁)
    (hpin : S.r i j a ≤ C₇ * F.p) (ss : F.ss ≤ 1)
    (n : 1 ≤ S.N) (q : F.Q⁻¹ ≤ S.N ^ (1/6:ℝ))
    {E : Set ℝ} (me : MeasurableSet E) (sub : E ⊆ Icc 0 S.t₁)
    (far : ∀ t ∈ E, S.N ^ (-(1/4:ℝ)) ≤ |t-a|) :
    let c := F.c / (1+C₇/F.c)
    (∫ t in E, (S.N * S.r i j t ^ 2)⁻¹) ≤ F.K₂ / c * S.N ^ (-(3/10:ℝ)) := by
  let c := F.c / (1+C₇/F.c)
  have gp := zero_lt_one.trans_le (F.pin_one ha hpin)
  have cp := F.hc
  have qp := F.hQ
  have np := S.hN
  have e : 0 < c := by unfold c; positivity
  have l : c * C₇ ≤ 1 := by
    rw [show c = F.c / (1+C₇/F.c) by rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    have u : C₇ ≤ C₇/F.c := (le_div_iff₀ cp).mpr (mul_le_of_le_one_right gp.le F.law.cu)
    linarith only [u,mul_le_of_le_one_left gp.le F.law.cu]
  let p := c * (S.N ^ (-(7/10:ℝ)) / F.Q)
  have pp : 0 < p := by unfold p; positivity
  have r (t : ℝ) (h : t ∈ E) : p ≤ S.r i j t := by
    rcases le_total |t-a| F.lag with w|w
    · exact (mul_le_mul_of_nonneg_left ((radius_near n qp q).trans
        ((mul_le_mul_of_nonneg_left (far t h) qp.le).trans
          (le_add_of_nonneg_left F.p_pos.le))) e.le).trans
        (F.radial_profile_at_pin ha hpin t (sub h) w).1
    · exact radius_far n qp q (F.hsep t (sub h)) e gp l (F.remote_height ha hpin ss (sub h) w)
  refine (F.law.cutoff pp me sub r).2.trans_eq ?_
  have low : 0 < S.N ^ (-(7/10:ℝ)) := by positivity
  have eq : S.N * S.N ^ (-(7/10:ℝ)) * S.N ^ (-(3/10:ℝ)) = 1 := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one S.N]
    rw [← Real.rpow_add np,← Real.rpow_add np]
    norm_num
  change F.K₂ * pulseTheta S.N p F.Q * F.Q = F.K₂ / c * _
  unfold pulseTheta p
  field_simp
  linear_combination -F.K₂ * eq

end Profile
end Passages
end
end CoulombR12
