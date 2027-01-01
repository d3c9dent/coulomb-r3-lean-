import CoulombR12.AnchorDetails.Radius
import CoulombR12.LaunchDetails.Log
import CoulombR12.PaperPowers.Marks

/-! Both little-o comparisons in the tree propagation use the same choice of ν₁ as the parameter list. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open CoulombR12.Tree (μ₀ μ₁)
open Restoration (R)
open scoped Interval
variable {B : IntervalBackground} {N s t C τ δ χ ν Q M : ℝ} {X : ℝ → Pair} {x : Pair}

open Asymptotics

lemma dominate (z : 2*μ₁+ν < χ) (C : ℝ) :
    (fun n : ℕ => C * (n:ℝ)^ν * R (2*μ₁) n) =o[atTop]
      (fun n : ℕ => R χ n) := by
  have i : ∀ᶠ n : ℕ in atTop, (-(1/2:ℝ)+2*μ₁+ν) + (χ-(2*μ₁+ν)) ≤ -(1/2:ℝ)+χ :=
    Eventually.of_forall fun _ => by linarith
  have k := LaunchDetails.uniform_power (a:=fun _ => -(1/2:ℝ)+2*μ₁+ν)
    (b:=fun _ => -(1/2:ℝ)+χ) (sub_pos.mpr z) i C 0
  refine k.congr' ?_ (EventuallyEq.refl ..)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have p : (0:ℝ) < n := by exact_mod_cast hn
  dsimp [R]
  rw [Real.rpow_zero,Real.rpow_add p (-(1/2:ℝ)+2*μ₁) ν]
  ring

theorem propagation {J₀ : ℕ} {lam α ψ : ℝ} (a : PaperPowers.First J₀ lam α ψ ν) (C : ℝ) :
    ((fun n : ℕ => C * R (2*μ₁) n) =o[atTop] (fun n : ℕ => R (3*μ₁) n)) ∧
    ((fun n : ℕ => C * (n:ℝ)^(3*ν) * R (2*μ₁) n) =o[atTop]
      (fun n : ℕ => R (4*μ₁) n)) := by
  have j := a.decay
  have v := a.pos
  refine ⟨?_,dominate (by linarith only [j,v]) C⟩
  simpa only [Real.rpow_zero,mul_one] using
    (dominate (ν:=0) (χ:=3*μ₁) (by linarith only [j,v]) C)

end
end CoulombR12.AnchorDetails
