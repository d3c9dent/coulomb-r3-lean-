import CoulombR12.RecordCover.Count

/-! The polynomial factors and all tree costs are absorbed into one exponential. The rate is fixed before the grid parameters are chosen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RecordCover
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}
open TraversalDetails
variable {J : ℕ}

def rate (k : ℕ) (A C D L : ℝ) :=
  (k:ℝ) + (k:ℝ)*k + (D+1) + 2*(D+1)*2 + (6*k:ℝ)*(2*(A+1)+3) +
    (9*k:ℝ) + 4*(D+1)*choices k C L

theorem exp_power (m : ℕ) {x : ℝ} (pos : 0 ≤ x) : x^m ≤ Real.exp ((m:ℝ)*x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ pos ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

theorem growth {A z : ℝ} (ap : 0 ≤ A) (np : 0 < (n:ℝ)) (log : Real.log n ≤ z)
    (one : 1 ≤ z) (cap : (J:ℝ) ≤ (D+1)*z) :
    budget k n J A C L ≤ Real.exp (rate k A C D L*z) := by
  have pc := zero_le_one.trans (choices_one k C L)
  have nval (m : ℕ) : (n:ℝ)^m ≤ Real.exp ((m:ℝ)*z) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ np.le ((Real.log_le_iff_le_exp np).mp log) _
  have init (m : ℕ) {x : ℝ} (p : 0 ≤ x) :
      x^m ≤ Real.exp ((m:ℝ)*x*z) :=
    (exp_power m p).trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) one))
  have j : (J:ℝ) ≤ Real.exp ((D+1)*z) :=
    cap.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have repeated (m : ℕ) {x : ℝ} (p : 0 ≤ x) :
      x^(m*J) ≤ Real.exp (m*(D+1)*x*z) := by
    refine (exp_power _ p).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_mul,show (m:ℝ)*(D+1)*x*z = m*((D+1)*z)*x by ring]
    gcongr
  have a := init k (Nat.cast_nonneg k)
  have q := repeated 2 (by norm_num : (0:ℝ) ≤ 2)
  have u := init (6*k) (by positivity : (0:ℝ) ≤ 2*(A+1)+3)
  have v := repeated 4 pc
  have w := nval k
  have h := nval (9*k)
  calc
    budget k n J A C L ≤ Real.exp (k*z) *
        (Real.exp (k*(k:ℝ)*z) * (Real.exp ((D+1)*z) * Real.exp ((↑(2:ℕ):ℝ)*(D+1)*2*z))) *
        (Real.exp (↑(6*k)*(2*(A+1)+3)*z) * Real.exp (↑(9*k)*z) *
          Real.exp ((↑(4:ℕ):ℝ)*(D+1)*choices k C L*z)) := by
            unfold budget initial
            gcongr
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      unfold rate
      push_cast
      ring

end
end CoulombR12.RecordCover
