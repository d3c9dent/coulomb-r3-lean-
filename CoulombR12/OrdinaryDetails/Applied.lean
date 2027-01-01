import CoulombR12.OrdinaryDetails.Estimate
import CoulombR12.JacobianDetails.Scale

/-! The scalar-row and logarithmic estimates for the actual stage with the two opposing endpoint forces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open JacobianDetails
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {P η X Y r : ℝ}
    {p q : V} {F : Path a (Op R3)} {k f h : ℝ → ℝ} {t u K m c : ℝ}

/-- Apply the scalar insertion lemma directly to the ordinary edge.
A single row envelope covers all parameters with regular determinant. -/
theorem insert_edge (quiet : L.Silent ha A p q) (d : Dynamic A)
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0) (M : Dominates F k)
    (k₀ : (∫ v in Icc 0 a, k v) ≤ K) (m₀ : (∫ v in Icc 0 a, |v-c| * k v) ≤ m)
    (small : peak L ha A * (9*(6*(8*(9*peak L ha A)*(2*K*m)))) ≤ 1/2) :
    let X := peak L ha A
    let P := 6*(2*(9*X)*K)
    let η := 9*(6*(8*(9*X)*(2*K*m)))
    ∀ r ∈ Icc (0:ℝ) 1,
      let C := stage A (boost (pair p q F)) r
      (L.matrix ha C).det ≠ 0 ∧ peak L ha C ≤ 2*X*(1+P) ∧
      |Real.log (|(L.matrix ha C).det| / |(L.matrix ha A).det|)| ≤ 2*X*(1+P)*η := by
  have nz : 0 ≤ m := (distance_nn M c).trans m₀
  have nk := (setIntegral_nonneg measurableSet_Icc fun _ h => M.nonneg h).trans k₀
  have b := attained ha A fit
  have x := zero_le_one.trans b.1
  exact insertion fit reg (pair_acc p q F) (by positivity) (by positivity) small
    (fun r hr ok => scaled (by norm_num : (0:ℝ) ≤ 9)
      (ordinary quiet d (to_block b) fit reg
        (by rw [abs_of_nonneg hr.1]; exact hr.2) ok
        (to_block (attained ha _ fit)) M k₀ m₀))

end
end CoulombR12.OrdinaryDetails
