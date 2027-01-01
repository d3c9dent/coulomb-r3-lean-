import CoulombR12.Primitive.Accuracy
import CoulombR12.RoughScales.Rough

/-! Encode the logarithmic prefactor in a variable error exponent. The weight threshold for retained forces is unchanged. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RoughError
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Primitive Returns
open scoped Interval
open Asymptotics
variable {N D G : ℝ}
set_option synthInstance.maxSize 8192

def principal (N : ℝ) := N^(-(1/2:ℝ)) * N^((1-Route.h₀)/2)
def rhs (N : ℝ) := principal N + N^(-(1/10:ℝ))

lemma principal_eq (np : 0 < N) : principal N = N^(-(Route.h₀/2)) := by
  rw [principal,←Real.rpow_add np]
  congr 1
  ring

lemma little (C : ℝ) :
    (fun n : ℕ => (1+Real.log n)^C * rhs n) =o[atTop] (fun n => Route.coarse n) :=
  RoughScales.nat_rough C

lemma exponent : reduced.threshold = 1-Route.h₀ := by
  norm_num [reduced,Route.h₀,Monitor.h₀]

lemma multiplier (hn : 1 < N) (g : 1 < G) (u : G < N^(Route.h₀/2)) :
    ∃ l : Primitive.Level, l.threshold = reduced.threshold ∧ price l N = G*principal N := by
  let t := Real.log G/Real.log N
  have np := zero_lt_one.trans hn
  have gp := zero_lt_one.trans g
  have lp := Real.log_pos hn
  have tp : 0 < t := div_pos (Real.log_pos g) lp
  have a := Real.log_lt_log gp u
  rw [Real.log_rpow np] at a
  have b : t < Route.h₀/2 := (div_lt_iff₀ lp).mpr a
  let l : Primitive.Level := {
    threshold := reduced.threshold
    loss := Route.h₀/2-t
    hard := reduced.hard
    pos := sub_pos.mpr b
    max := by linarith [show Route.h₀/2 ≤ 1/8 by norm_num [Route.h₀] ]
    slack := by rw [exponent]; linarith }
  refine ⟨l,rfl,?_⟩
  have v : N^t = G := by
    rw [Real.rpow_def_of_pos np,mul_comm]
    unfold t
    rw [div_mul_cancel₀ _ lp.ne',Real.exp_log gp]
  change N^(-(Route.h₀/2-t)) = _
  rw [principal_eq np,show -(Route.h₀/2-t) = t + -(Route.h₀/2) by ring,
    Real.rpow_add np,v]

theorem level (dg : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∃ l : Primitive.Level,
      l.threshold = reduced.threshold ∧ price l n = D * Real.log n * principal n := by
  have hp : 0 < Route.h₀/2 := by norm_num [Route.h₀]
  filter_upwards [eventually_ge_atTop (3:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power hp (zero_lt_one.trans_le dg))]
    with n hn hi
  have u : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have z := one_lt_log_of_three_le u
  exact multiplier (by linarith : 1 < (n:ℝ))
    (z.trans_le (le_mul_of_one_le_left (by linarith) dg)) hi

end
end CoulombR12.RoughError
