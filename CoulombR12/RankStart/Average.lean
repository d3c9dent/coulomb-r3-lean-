import CoulombR12.RankStart.Peak

/-! The expected total rank charge with the polynomial in the number of vertices and both constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankStart
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial
variable {n k : ℕ} {a T b s D Z σ : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {P : GroupSystem n} {u : Graph.Settings} {r : Coordinates.Range}
  {J : Set PhasePoint} {E : Set (State n)} {hn : 3 ≤ n}
set_option synthInstance.maxSize 8192

def upper (F : FlowData a T) (u : Graph.Settings) (D Z : ℝ)
    (hn : 3 ≤ n) (k : ℕ) (E : Set (State n)) :=
  ∫⁻ y, E.indicator (peak F u D Z hn k) y ∂samples F.extended (Fin n)

def series (F : FlowData a T) (u : Graph.Settings) (n k : ℕ) :=
  StartSeries.charge k*n*
    StartSeries.series k (Real.exp 1*Initial.constant F.extended u.A/Real.log n)

theorem estimate (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (hz : u.ζ ≤ Opening.rate)
    (e : ∀ y ∈ E, Before F r u b J y) (D Z : ℝ) (hn : 3 ≤ n)
    (fit : 2*Start.labelRate r.R*Initial.constant F.extended u.A ≤ Real.log n)
    (g : (n:ℝ)^(exponent F u.ψ) * (n:ℝ)^(-1-ud) ≤ 1 / (n*Real.log n)) :
    upper F u D Z hn r.R E ≤ ENNReal.ofReal (series F u n r.R) ∧
      series F u n r.R ≤ 2*StartSeries.charge r.R*n := by
  let a := bothKernel m p u.ap nl l
  let C := Initial.constant F.extended u.A
  have cp : 0 < C := constant_pos _ u.ap
  have np := zero_lt_one.trans nl
  have lp := Real.log_pos nl
  have c : 0 ≤ C/(n*Real.log n) := by positivity
  have f : Start.labelRate r.R * n * (C/(n*Real.log n)) ≤ 1/2 := by
    change 2*Start.labelRate r.R*C ≤ Real.log n at fit
    field_simp
    linarith
  have q := kernel_price m p u.ap nl l g
  have h := StartSeries.mean a nl.le r.R c q f
  rw [show Real.exp 1*n*(C/(n*Real.log n)) = Real.exp 1*C/Real.log n by field_simp] at h
  constructor
  · rw [series,StartSeries.charge,mul_assoc (r.R+1:ℝ) _ (n:ℝ),mul_assoc (r.R+1:ℝ),
      ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right h _)
    rw [←lintegral_const_mul _ (Leaves.cover_meas a (Fin n) r.R)]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      exact dominated m p nl l hz (e y hy) D Z hn
    rw [indicator_of_notMem hy]
    exact bot_le
  have t : 4^r.R*(Real.exp 1*C/Real.log n) ≤ 1/2 := by
    change 2*Start.labelRate r.R*C ≤ Real.log n at fit
    unfold Start.labelRate at fit
    field_simp
    linarith
  have z := (StartSeries.bounds (by positivity) t).2
  have b : 0 ≤ StartSeries.charge r.R :=
    mul_nonneg (by positivity) (StartSeries.factor_pos _).le
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ StartSeries.charge r.R*n)).trans
    (le_of_eq (by ring))

end
end CoulombR12.RankStart
