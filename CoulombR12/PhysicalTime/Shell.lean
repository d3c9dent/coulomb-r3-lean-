import CoulombR12.PhysicalTime.Switch

/-! The physical change of time on any larger admissible central window, uniform across both dyadic levels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PhysicalTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Passages Graph Angles Dates Outer
variable {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {cal : Calibration B} {e : LocalEdge P}

theorem shell {q h M : ℝ} (u : Settings) (z : Graph.Setup P) (app : cal.Applies e)
    (inside : centralK cal ≤ M) (hp : 0 < h) (ht : h ≤ primary e)
    (speed : e.initialScale ≤ 2*q) :
    timeLaw29 (physical B u e) (band e M) ≤
      ENNReal.ofReal ((2*u.A/cal.lower)*Real.log P.N*(q/h)) • physical B u e := by
  let μ := physical B u e
  let _ := (z.omega B u e).finite
  have ord : band e (centralK cal) ⊆ band e M := by
    have p : 0 ≤ duration e := by
      unfold duration
      exact div_nonneg (by unfold impact GroupSystem.r; exact norm_nonneg _) (z.pos e).le
    exact fun t m => le_trans m (mul_le_mul_of_nonneg_right inside p)
  have cmp := measure_mono (μ:=μ) ord
  obtain ⟨pos,inv⟩ := inverse_mass u z app
  have nz : μ (band e M) ≠ 0 := by
    intro he
    have note : μ (band e (centralK cal)) = 0 := le_bot_iff.mp (cmp.trans he.le)
    have := pos.ne'
    exact this (by change (μ _).toReal = 0; rw [note]; rfl)
  have cost : factor cal u e ≤ (2*u.A/cal.lower)*Real.log P.N*(q/h) := by
    have l := log_pos_of_three_le z.n₃
    have c := cal.lp
    have a := u.ap
    refine (mul_le_mul_of_nonneg_left (show e.initialScale/primary e ≤ 2*q/h by
      exact (div_le_div_of_nonneg_left (z.pos e).le hp ht).trans
        (div_le_div_of_nonneg_right speed hp.le))
      (by positivity : 0 ≤ u.A*Real.log P.N/cal.lower)).trans_eq ?_
    ring
  intro E
  rw [timeLaw29,ite_eq_right nz,ProbabilityTheory.cond_apply (band_meas ..),smul_apply,smul_eq_mul]
  exact mul_le_mul' ((ENNReal.inv_le_inv.mpr cmp).trans
    (inv.trans (ENNReal.ofReal_le_ofReal cost))) (measure_mono inter_subset_right)

end
end CoulombR12.PhysicalTime
