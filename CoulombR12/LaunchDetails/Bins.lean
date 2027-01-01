import CoulombR12.LaunchDetails.Log
import CoulombR12.Flight.Scale
import CoulombR12.Launch.Weighted
import CoulombR12.Initial.Free

/-! All three small-o bounds uniform to the last permitted dyadic bin, with the printed 499/1000 and 10⁻⁶. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Filter Asymptotics
variable {n m : ℕ} {x τ C ψ v N r : ℝ}

variable {X : ℕ → ℝ}

theorem radius (n : ℕ) (x : ℝ) :
    Flight.tolerance n x = (n:ℝ)^(-(499/1000:ℝ)*(1-x)) := by
  rw [Flight.tolerance,show (499/1000:ℝ) = 0.499 by norm_num]

theorem primitive (h : ∀ᶠ n in atTop, X n ≤ 1-Monitor.h₀ ∧ τ < (1-X n)/2000)
    (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(-(1/2:ℝ)+X n/2+τ)) =o[atTop]
      (fun n : ℕ => Flight.tolerance n (X n)) := by
  unfold Flight.tolerance
  apply uniform_power (δ:=1/10^9) (by norm_num) _ C r
  filter_upwards [h] with n p
  unfold Monitor.h₀ at p
  linarith [p.1,p.2]

theorem fine (h : ∀ᶠ n in atTop, (1:ℝ)/10000 ≤ X n) :
    LaunchTest.fine =o[atTop] (fun n : ℕ => Flight.tolerance n (X n)) := by
  have a := uniform_power (a:=fun _ => -(0.499:ℝ)) (b:=fun n : ℕ => -(0.499:ℝ)*(1-X n))
    (δ:=1/10^5) (by norm_num) (h.mono (fun n z => by linarith)) 1 0
  simp only [Real.rpow_zero,one_mul] at a
  exact a

theorem flight (h : ∀ᶠ n in atTop, X n ≤ 1-Monitor.h₀) (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * Flight.tolerance n (X n) ^ (1/10^6:ℝ)) =o[atTop]
      LaunchTest.tolerance := by
  have a := uniform_power (a:=fun n : ℕ => -(0.499:ℝ)*(1-X n)*(1/10^6:ℝ))
    (b:=fun _ => -Initial.regularity) (δ:=1/10^12) (by norm_num)
    (h.mono (fun n z => by
      unfold Monitor.h₀ at z
      unfold Initial.regularity
      linarith)) C r
  simp only [Flight.tolerance,←Real.rpow_mul (Nat.cast_nonneg _)]
  exact a

end
end CoulombR12.LaunchDetails
