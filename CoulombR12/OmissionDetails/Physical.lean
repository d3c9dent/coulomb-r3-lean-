import CoulombR12.OmissionDetails.Scale

/-! Specialize to the calibrated isolated profile and its actual physical mass. The explicit loss is log(N) to the power 3/2. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OmissionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles
open Filter Asymptotics
variable {n : ℕ} {N p Q w L U C x y τ ψ b δ G G₀ d lam ε r M μ a : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {A : Graph.Settings}
    {B : VlasovBackground} {cal : Calibration B}

def fee (cal : Calibration B) (A : Graph.Settings) :=
  Real.sqrt (A.A/cal.lower) * Dates.cost cal A

theorem bound (cal : Calibration B) (A : Graph.Settings) (hn : 3 ≤ P.N)
    (app : cal.Applies e) (dy : P.N^y ≤ Dates.mass B A e)
    (peak : primary e ≤ P.N^(-A.ψ/100)) (τ : ℝ) :
    radius P.N y τ / impact e ≤
      Real.sqrt (A.A/cal.lower * Real.log P.N) *
        (P.N^τ*e.initialScale*Dates.mass B A e) ∧
    P.N^τ*e.initialScale*Dates.mass B A e ≤
      Dates.cost cal A * Real.log P.N * P.N^(τ-A.ψ/100) := by
  have upper := Dates.mass_upper A hn app
  have b := cal.lower_bound A.ap A.tp hn e app
  obtain ⟨F,q,_⟩ := app
  have qp : 0 < e.initialScale := F.hQ.trans_eq q
  have pp : 0 < impact e := F.p_pos
  have lp := log_pos_of_three_le hn
  have cp : 0 < Dates.cost cal A := by
    unfold Dates.cost Calibration.qf
    positivity [B.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,A.ap]
  rw [Angles.from_weight F q,Profile.Wscale,q,inv_mul_eq_div,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos A.ap lp),mul_comm cal.lower,←le_div_iff₀ cal.lp] at b
  refine ⟨quotient P.hN pp qp (by positivity [A.ap,cal.lp]) dy ?_ τ,
    low P.hN pp qp (mul_pos cp lp).le upper peak τ⟩
  refine le_trans b ?_
  change Dates.mass B A e * _ / _ ≤ _
  exact le_of_eq (by ring)

theorem ratio (cal : Calibration B) (A : Graph.Settings) (hn : 3 ≤ P.N)
    (app : cal.Applies e) (dy : P.N^y ≤ Dates.mass B A e)
    (peak : primary e ≤ P.N^(-A.ψ/100)) (τ : ℝ) :
    radius P.N y τ / impact e ≤
      fee cal A * Real.log P.N^(3/2:ℝ) * P.N^(τ-A.ψ/100) := by
  obtain ⟨s,t⟩ := bound cal A hn app dy peak τ
  refine (s.trans (mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg _))).trans_eq ?_
  have h := log_pos_of_three_le hn
  unfold fee
  rw [Real.sqrt_mul (by positivity [A.ap,cal.lp] : 0 ≤ A.A/cal.lower),
    show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add h,Real.rpow_one,Real.sqrt_eq_rpow (Real.log P.N)]
  ring

end
end CoulombR12.OmissionDetails
