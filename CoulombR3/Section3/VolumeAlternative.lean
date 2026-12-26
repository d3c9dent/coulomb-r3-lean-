import CoulombR3.Section3.VolumeBlock
import CoulombR3.Section3.VolumeCompare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


def alternative (a T X p q : ℝ) (j : RoughPin) :=
  if j ∈ slab a T (X*p) (X*q) then ENNReal.ofReal ((p^3*q)⁻¹) else 0

lemma alt_meas (a T X p q : ℝ) : Measurable (alternative a T X p q) :=
  Measurable.ite (slab_meas ..) measurable_const measurable_const

lemma alt_box (a T X p q : ℝ) : InBox (alternative a T X p q) a T (X*p) (X*q) ((p^3*q)⁻¹) := by
  intro j h
  by_cases f : j ∈ slab a T (X*p) (X*q)
  · exact ⟨f,by simp [alternative,f]⟩
  simp [alternative,f] at h

theorem alternative_law {X : ℝ} (tp : 0 < T) (ap : 0 < a) (xp : 0 < X)
    (pp : 0 < p) (qp : 0 < q) (b : q ≤ 2) :
    volume.withDensity (alternative a T X p q) univ ≤
      ENNReal.ofReal ((T+a) * unitBallVolumeR3^2 * X^6 * 4) ∧
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      volume.withDensity (alternative a T X p q) ≤ ENNReal.ofReal (unitBallVolumeR3 * X^4) •
        FreePin.ref a T (2*X) m := by
  have e := alt_box a T X p q
  have zp := unitBallVolumeR3_nonneg
  constructor
  · refine (e.mass (by positivity) (by positivity) tp ap (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (T+a) * unitBallVolumeR3^2 * X^6 * q^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have f := e.rough (by positivity) (by positivity) (by positivity) (by positivity : 0 < 2*X)
    (by nlinarith)
  rwa [show (p^3*q)⁻¹ * (X*q) * (unitBallVolumeR3 * (X*p)^3) = unitBallVolumeR3*X^4
    by field_simp] at f

lemma scale_price {M F : ℝ} (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    (mp : 0 ≤ M) (t : p^3*q ≤ F * (r^3*u)) :
    M/(r^3*u) ≤ M*F*(p^3*q)⁻¹ := by
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc M F]
  exact mul_le_mul_of_nonneg_left t mp

lemma Mark.alternative_cost (m : Mark N R z) (e : s ≤ T)
    (tp : 0 < T) (ap : 0 < a) (pa : 0 < A) (dp : 0 ≤ d)
    (f : N^(-(1/2:ℝ)-d) ≤ ‖z.1‖) (b : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (y : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d)
    (p₀ : ‖z.1‖ ≤ p) (p₁ : p ≤ 2*‖z.1‖)
    (q₀ : scale N z ≤ q) (q₁ : q ≤ 2*scale N z) :
    rate N a (blockLen T N) A s (t,z) ≤
    ENNReal.ofReal (markFee T a R A * Real.log N * (128 * N^(12*d))) *
      alternative a T (R+4) (p+boxScaleP0 N d) q (t,z') := by
  by_cases h : rate N a (blockLen T N) A s (t,z) = 0
  · rw [h]; exact bot_le
  obtain ⟨c,x,v⟩ := m.near h e tp ap b y
  have n := m.npos
  have r := m.pos
  have u := m.qp
  have p' := r.trans_le p₀
  have q' := u.trans_le q₀
  have d' := boxScaleP0_pos (d:=d) n
  have g := m.rpos
  have w : (t,z') ∈ slab a T ((R+4)*(p+boxScaleP0 N d)) ((R+4)*q) := by
    refine ⟨c.1,?_,?_⟩
    · change z'.1 ∈ FreePin.ball _
      simp only [FreePin.ball,Metric.mem_closedBall,dist_zero_right]
      nlinarith
    change z'.2 ∈ FreePin.ball _
    simp only [FreePin.ball,Metric.mem_closedBall,dist_zero_right]
    exact (le_max_left ..).trans (v.trans (by gcongr))
  have l := log_pos_of_three_le m.big
  have m₀ := markFee_pos tp ap g pa
  rw [alternative,ite_eq_left w,←ENNReal.ofReal_mul (by positivity)]
  refine (m.point tp ap pa s t).trans (ENNReal.ofReal_le_ofReal
    (scale_price (by positivity) q' r u (by positivity) ?_))
  have k := (div_le_iff₀ (by positivity : 0 < ‖z.1‖^3)).mp
    (bridge_scale_cube_ratio (by linarith [m.big] : 1 ≤ N) dp f)
  calc
    _ ≤ (2*(‖z.1‖+boxScaleP0 N d))^3 * (2*scale N z) := by gcongr; linarith
    _ = (‖z.1‖+boxScaleP0 N d)^3 * (16*scale N z) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 16*scale N z)).trans_eq (by ring)

end
end CoulombR3.Section3.TreeVolume
