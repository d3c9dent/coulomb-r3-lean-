import CoulombR12.InitialMarks.Triple

/-! After the cost of one unconditional mark every second-edge power leaves at least 2d of slack. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

lemma exponent (g : fineMark ψ) (h : 14/10 ≤ p) :
    (-99*p/100 ≤ -1-60*ψ-2*ud) ∧
    (-2+60*ψ ≤ -1-60*ψ-2*ud) ∧
    (-1+2*ψ + -(3*ud) ≤ -1-60*ψ-2*ud) ∧
    (-1+2*ψ + -regularity ≤ -1-60*ψ-2*ud) := by
  obtain ⟨a,b⟩ := g
  unfold ud regularity at *
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

lemma slow_power (np : 0 < N) (ψ : ℝ) : Marks.cutoff N ψ ^6 = N^(-2+60*ψ) := by
  rw [Marks.cutoff,← Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

def coeff (F : FlowData a T) (A p : ℝ) :=
  InitialDetails.fee (original F.extended) A p + (toll F.extended+forecastFee F*2)

lemma coeff_nn (F : FlowData a T) (ha : 0 < A) (p : ℝ) :
    0 ≤ coeff F A p :=
  add_nonneg (InitialDetails.fee_nn _ ha p)
    (add_nonneg (toll_nonneg _) (mul_nonneg (forecast_nn _) (by norm_num)))

theorem sibling_cost (F : FlowData a T) (hn : 3 ≤ N) (ha : 0 < A)
    (g : fineMark ψ) (hp : 14/10 ≤ p) :
    physical F N A p + row F N ψ ≤
      coeff F A p * Real.log N * N^(-1-60*ψ-2*ud) := by
  have nl : 1 ≤ N := by linarith
  have np := zero_lt_one.trans_le nl
  have l := (one_lt_log_of_three_le hn).le
  have ln := zero_le_one.trans l
  obtain ⟨a,b,c,d⟩ := exponent g hp
  have u := Real.rpow_le_rpow_of_exponent_le nl a
  have v := Real.rpow_le_rpow_of_exponent_le nl b
  have w : scale N ψ ≤ 2*N^(-1-60*ψ-2*ud) := by
    rw [scale,mul_add,←Real.rpow_add np,←Real.rpow_add np,two_mul (N^(-1-60*ψ-2*ud))]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le nl c)
      (Real.rpow_le_rpow_of_exponent_le nl d)
  have f := InitialDetails.fee_nn (original F.extended) ha p
  have t := toll_nonneg F.extended
  have s := forecast_nn F
  rw [physical,row,slow_power np,coeff,add_mul,add_mul,add_mul,add_mul]
  refine add_le_add (mul_le_mul (le_mul_of_one_le_right f l) u (by positivity)
    (by positivity)) (add_le_add (mul_le_mul (le_mul_of_one_le_right t l) v
    (by positivity) (by positivity)) ?_)
  exact (mul_le_mul_of_nonneg_left w
    (mul_nonneg s ln)).trans (le_of_eq (by ring))

end
end CoulombR12.InitialMarks
