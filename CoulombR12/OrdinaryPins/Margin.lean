import CoulombR12.OrdinaryPins.Point

/-! Exact exponent gaps for p*, p_z, and the long-lag estimate after translation. The logarithmic power can be any fixed real. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Passages
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open Excisions (gap radius)
open Filter Asymptotics
variable {a T : ℝ} {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a T}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {i l : Fin n} {e : RoughPin}
    {N q r w d v C t y α : ℝ}

lemma small {x y : ℝ} (p : x < y) (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^x) =o[atTop]
      (fun n : ℕ => (n:ℝ)^y) :=
  LaunchDetails.uniform_power (a:=fun _ => x) (b:=fun _ => y) (sub_pos.mpr p)
    (Eventually.of_forall fun _ => by linarith) C r

lemma term {x y : ℝ} (p : x < y) (C : ℝ) :
    (fun n : ℕ => C * (n:ℝ)^x) =o[atTop] (fun n : ℕ => (n:ℝ)^y) := by
  simpa only [Real.rpow_zero,mul_one] using small p C 0

theorem budget (dp : d ≤ 1/100000) : exponent d < -(0.4992:ℝ) := by
  norm_num [exponent,Fan.α₀,Fan.β₀,Fan.γ₀,ud]
  linarith only [dp]

theorem pinrad (dp : d ≤ 1/100000) (vp : 3*v ≤ 1/10000) (C : ℝ) :
    ((fun n : ℕ => C * (n:ℝ)^exponent d + C * boxScaleP0 n v) =o[atTop]
      (fun n : ℕ => scale n)) ∧
    ((fun n : ℕ => C * (n:ℝ)^exponent d) =o[atTop] (fun n : ℕ => Excisions.radius n)) := by
  have a := budget dp
  refine ⟨(term a C).add ?_,term (show exponent d < -(48/100:ℝ) by linarith only [a]) C⟩
  refine (term (show -(1/2:ℝ)+3*v < -0.4992 by linarith only [vp]) C).congr'
    ?_ (EventuallyEq.refl ..)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n nn
  rw [boxScaleP0,Real.rpow_add (by exact_mod_cast nn : 0 < (n:ℝ))]

theorem long (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r *
      ((n:ℝ)^(-2*ud)+(n:ℝ)^(ud-10^(-(12:ℤ))))) =o[atTop]
      (fun n : ℕ => (n:ℝ)^(-Fan.η/1000)) := by
  simp_rw [mul_add]
  exact (small (by norm_num [Fan.η,ud]) C r).add (small (by norm_num [Fan.η,ud]) C r)

end
end CoulombR12.OrdinaryPins
