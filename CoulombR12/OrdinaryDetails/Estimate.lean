import CoulombR12.OrdinaryDetails.Six
import CoulombR12.OrdinaryDetails.Correction

/-! Ordinary-edge envelopes for the scalar insertion theorem with explicit constants 12 and 96. -/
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

variable (quiet : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (hr : |r| ≤ 1) (ok : (L.matrix ha (stage A (boost (pair p q F)) r)).det ≠ 0)
    (y : L.Bound ha (stage A (boost (pair p q F)) r) Y)
    (M : Dominates F k)
include quiet d b fit reg hr ok y M

theorem ordinary (k₀ : (∫ v in Icc 0 a, k v) ≤ K)
    (m₀ : (∫ v in Icc 0 a, |v-c| * k v) ≤ m) :
    Estimate L ha (stage A (boost (pair p q F)) r) (pair p q F)
      (6*(2*X*K)) (6*(8*X*(2*K*m))) Y := by
  obtain ⟨iz,z⟩ := double M k₀ m₀
  have b0 := b.1
  refine six (f:=fun t => 2*X*k t) (h:=fun t => 8*X*(k t*distance a k t)) ?_ ?_
    ((M.1.integrableOn_Icc (μ:=volume)).const_mul _) (iz.const_mul _) ?_ ?_
    (fun _ hu i x hx t ht => row quiet d b fit reg hr ok y M hu i x hx t ht)
  · intro t ht
    exact mul_nonneg (by positivity) (M.nonneg ht)
  · intro t ht
    exact mul_nonneg (by positivity) (mul_nonneg (M.nonneg ht) (distance_nn M t))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left k₀ (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left z (by positivity)

end
end CoulombR12.OrdinaryDetails
