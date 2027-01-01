import CoulombR12.PhysicalClamp.Accuracy

/-! Use the lower physical weight in the dyadic bin to bound the integrated clamped force with its explicit square-root logarithm. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AdjacentChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open ClampedField
open Returns (Threshold)
open scoped Interval
variable {N C ε M H T c q p u σ t l r v a K : ℝ} {R : Scale}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {f : Profile P e.left e.right} {cal : Calibration B}

lemma weight (m : CoreEstimate.Match cal f) (A : Graph.Settings) (n₃ : 3 ≤ P.N)
    (bill : Dates.mass B A e ≤ 2*P.N^M) :
    f.Wscale ≤ (2*A.A*Real.log P.N/cal.lower)*P.N^M := by
  have g := (cal.lower_bound A.ap A.tp n₃ e (CyclePowers.applied m)).trans bill
  have u := mul_pos A.ap (log_pos_of_three_le n₃)
  have l := cal.lp
  rw [from_weight f m.speed,mul_assoc,inv_mul_le_iff₀ u] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ l]
  linarith only [g]

variable {C₇ : ℝ}

lemma impulse (m : CoreEstimate.Match cal f) (A : Graph.Settings) (n₃ : 3 ≤ P.N)
    (bill : Dates.mass B A e ≤ 2*P.N^M) (rn : R.n = P.N)
    (v : RetainedForce.Bin f C₇ R.c R.p R.q) :
    2*R.impulse ≤ (32/R.c^2)*Real.sqrt (2*A.A*Real.log P.N/cal.lower)*
      Marks.raw P.N (M/2) := by
  have x := P.hN
  have y := f.p_pos
  have z := f.hQ
  have rp := R.hp
  have rq := R.hq
  have rc := R.hc
  have h : R.impulse ≤ (16/R.c^2)*(1/(P.N*f.p*f.Q)) := by
    rw [Scale.impulse,Scale.major,rn]
    field_simp
    linarith only [mul_le_mul v.pl v.ql z.le (by positivity)]
  have k : 1/(P.N*f.p*f.Q) ≤ Real.sqrt (2*A.A*Real.log P.N/cal.lower)*
      Marks.raw P.N (M/2) := by
    apply le_of_sq_le_sq _ (by unfold Marks.raw;positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity [cal.lp,A.ap,log_pos_of_three_le n₃])]
    have s : (1/(P.N*f.p*f.Q))^2 = f.Wscale/P.N := by
      rw [Profile.Wscale,pulseAmp]
      field_simp
    rw [s,Marks.raw_sq x,←Real.rpow_add x,←mul_div_assoc]
    have r := weight m A n₃ bill
    rw [show M/2+M/2 = M by ring]
    exact div_le_div_of_nonneg_right r x.le
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left k (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end
end CoulombR12.AdjacentChange
