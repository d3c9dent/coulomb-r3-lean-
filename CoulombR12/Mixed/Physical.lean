import CoulombR12.Mixed.Diffuse
import CoulombR12.Mixed.Stopped

/-! Physical realization of Quiet and Light on every shorter prefix.
All data used for the estimates come from the full stopped prefix. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed.Inputs
open CoulombR3.Section2.Repeat Angles
variable {n : ℕ} {P : GroupSystem n} (e : LocalEdge P)
    {A H C ψ Tbar β : ℝ} {p : LocalTestParams} {B : VlasovBackground} {D : Calibration B}

def Amount (e : LocalEdge P) (B : VlasovBackground) (A H : ℝ) :=
  P.I_int e.left e.right (Icc 0 P.t₁) ≤ H *
    Real.sqrt (A * Real.log P.N * P.totalWeight e.left e.right B.T A / P.N)

variable (sc : Scale p A H ψ C P.N) (h0 : P.t₀ = 0) (ht : P.t₁ ≤ B.T)
  (bt : 0 < Tbar) (ha : 0 < A) (hh : 0 < H)
include sc h0 ht bt ha hh

theorem quiet (bt1 : Tbar ≤ 1) (tr : Amount e B A H)
    (cases : (e.dStar Tbar).real univ ≤ P.N ^ (-p.a/2) ∨
      ((e.omega B.T Tbar A).real univ ≤ P.N ^ (4*p.sigma) ∧
        e.outsideMass B.T Tbar A ≤ P.N ^ (-(1/1000:ℝ)))) :
    Quiet p P.N P.t₁ (Repeat.radius e) := by
  refine ⟨regular e h0 le_rfl,ht.trans B.hT_le_one,?_,?_⟩
  · intro v l
    rcases cases with u|⟨x,y⟩
    · exact Inputs.weak e B bt h0 l ht sc.old u
    · exact Inputs.recent_input e B bt h0 l bt1 ht sc.old ha hh tr x y
  · intro v l
    have z₀ := sc.zp
    have x : 0 < splitScale P.N := Real.rpow_pos_of_pos P.hN _
    rcases cases with h|⟨w,_⟩
    · have y := (mass_mono e h0 (Icc_subset_Icc_right l)).trans
        ((mass_weak e h0 bt).trans (h.trans sc.old.weak))
      exact (mul_le_mul_of_nonneg_left y x.le).trans (mul_le_of_le_one_left z₀.le
        (Real.rpow_le_one_of_one_le_of_nonpos sc.one (by norm_num)))
    · have y := mass_weight e h0 ha B.hT sc.old.three (Tbar := Tbar)
        MeasurableSet.univ (Icc_subset_Icc_right l) (subset_univ _)
      exact (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left w
        (mul_pos ha (log_pos_of_three_le sc.old.three)).le)) x.le).trans sc.recent

theorem light_case (tr : Amount e B A H)
    (w : (e.omega B.T Tbar A).real univ ≤ P.N ^ p.nu) :
    Light p P.N P.t₁ (Repeat.radius e) := by
  have hr := regular e h0 le_rfl
  have a := (mul_pos ha (log_pos_of_three_le sc.old.three)).le
  refine ⟨hr,?_,?_⟩
  · intro v l
    have h := p.hnu_lt
    have x : p.nu ≤ 4*p.sigma := by unfold LocalTestParams.sigma; linarith [p.hlam_pos]
    have g := w.trans (Real.rpow_le_rpow_of_exponent_le sc.one x)
    rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right h0 e.property.2 hr.pos
      B.hT bt ha sc.old.three ht] at g
    exact (impulse_le e h0 l).trans (tr.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left g a) P.hN.le)) hh.le).trans sc.old.trace))
  · intro v l
    have y := mass_weight e h0 ha B.hT sc.old.three (Tbar := Tbar)
      MeasurableSet.univ (Icc_subset_Icc_right l) (subset_univ _)
    exact (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left w a))
      (Real.rpow_pos_of_pos P.hN _).le).trans sc.small
end Passages.Mixed.Inputs
end
end CoulombR12
