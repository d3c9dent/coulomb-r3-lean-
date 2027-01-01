import CoulombR12.RankStart.Peak

/-! Markov's inequality on a measurable majorant for the union over all ranks and physical histories. -/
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

theorem probability (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (hz : u.ζ ≤ Opening.rate)
    (hk : 2 ≤ Opening.rate*r.K)
    (e : ∀ y ∈ E, Before F r u b J y) (D Z : ℝ) (hn : 3 ≤ n)
    (fit : 2*Start.labelRate r.R*Initial.constant F.extended u.A ≤ Real.log n)
    (g : (n:ℝ)^(exponent F u.ψ) * (n:ℝ)^(-1-ud) ≤ 1 / (n*Real.log n)) :
    samples F.extended (Fin n) (E ∩ hit F r u D Z hn) ≤
      ENNReal.ofReal (Start.graphFee r.R*n/(n:ℝ)^(1+r.δ)) ∧
    Start.graphFee r.R*n/(n:ℝ)^(1+r.δ) = Start.graphFee r.R*(n:ℝ)^(-r.δ) := by
  let C := Initial.constant F.extended u.A
  have cp : 0 < C := constant_pos _ u.ap
  have np := zero_lt_one.trans nl
  have lp := Real.log_pos nl
  have c : 0 ≤ C/(n*Real.log n) := by positivity
  have f : Start.labelRate r.R * n * (C/(n*Real.log n)) ≤ 1/2 := by
    change 2*Start.labelRate r.R*C ≤ Real.log n at fit
    field_simp
    linarith
  have a := kernel_price m p u.ap nl l g
  have v := Leaves.probability _ nl.le r.R c a f r.δ
  have b : Start.graphFee r.R*n/(n:ℝ)^(1+r.δ) = Start.graphFee r.R*(n:ℝ)^(-r.δ) := by
    rw [Real.rpow_add np,Real.rpow_one,Real.rpow_neg np.le]
    field_simp
  refine ⟨?_,b⟩
  rw [b]
  refine (measure_mono ?_).trans v
  intro y h
  exact threshold m p nl l hz hk (e y h.1) h.2

end
end CoulombR12.RankStart
