import CoulombR12.Leaves.Mean
import CoulombR12.Leaves.Charges
import CoulombR12.Start.Premium

/-! The conditional price per edge, including inflation and the
allowance for the tree rank. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}


def exponent (F : FlowData a T) (ψ : ℝ) := Graph.inflation (background F) ψ + 3*Opening.rate
def constant (B : IntervalBackground) (A : ℝ) := 1 + Start.boostFee (original B) A

def bothKernel (m : MeasurableSet J) (p : paid F n ψ J) (ap : 0 < A)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log (n:ℝ)) : Leaves.Kernel (law F.extended) :=
  ((paidKernel m p).scale (ENNReal.ofReal ((n:ℝ)^(exponent F ψ)))).sum
    (ordinaryKernel F.extended (Start.payKernel (original F.extended) nl l ap))

theorem constant_pos (B : IntervalBackground) (ap : 0 < A) : 0 < constant B A := by
  obtain ⟨e,f⟩ := Start.pay_nn (original B) ap
  unfold constant Start.boostFee
  positivity

theorem log_room (g : d < ud) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^d * (n:ℝ)^(-1-ud) ≤ 1 / (n*Real.log (n:ℝ)) := by
  have t := (isLittleO_log_rpow_atTop (sub_pos.mpr g)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually t,eventually_gt_atTop (1:ℕ)] with n x h
  have l : 1 < (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans l
  have lp := Real.log_pos l
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos np _),one_mul] at x
  rw [le_div_iff₀ (by positivity),← Real.rpow_add np,← mul_assoc,← Real.rpow_add_one np.ne']
  refine (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ (n:ℝ)^(d+(-1-ud)+1))).trans_eq ?_
  rw [← Real.rpow_add np,show d+(-1-ud)+1+(ud-d) = 0 by ring,Real.rpow_zero]

theorem kernel_price (m : MeasurableSet J) (p : paid F n ψ J) (ap : 0 < A)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log (n:ℝ))
    (g : (n:ℝ)^(exponent F ψ) * (n:ℝ)^(-1-ud) ≤ 1 / (n*Real.log (n:ℝ))) :
    (bothKernel m p ap nl l).price ≤ ENNReal.ofReal (constant F.extended A / (n*Real.log (n:ℝ))) := by
  have np := zero_lt_one.trans nl
  have lp := Real.log_pos nl
  have v := Start.pay_nn (original F.extended) ap
  have k : 0 ≤ Start.boostFee (original F.extended) A := by unfold Start.boostFee; linarith [v.1,v.2]
  change ENNReal.ofReal ((n:ℝ)^(exponent F ψ)) * ENNReal.ofReal ((n:ℝ)^(-1-ud)) +
    ENNReal.ofReal (Start.boostFee (original F.extended) A / (n*Real.log (n:ℝ))) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    constant,add_div]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left g _)
end
end CoulombR12.Initial
