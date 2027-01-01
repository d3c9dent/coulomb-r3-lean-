import CoulombR12.LaunchPath.Endpoints
import CoulombR12.Comparison.Tests
import CoulombR12.Fan.Prices
import CoulombR12.Initial.Free

/-! The two phase buffers are actual half and full subpower layers. The observation displacement is o of the fine radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)

open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open Returns (Weights Threshold growth growth_pos)
open Exceptional (domainSize domain_pos)
open Comparison (region bound monitor)
open FreeLaunch (Rules half Target FollowsPrefix)
variable {W₀ : Weights} {c : ℝ} {m : ℕ} {S : Threshold W₀ (Initial.law F.extended)}

variable (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))

def radius (F : FlowData a T) (n : ℕ) := half n / growth F.toDensity

lemma radius_nn (F : FlowData a T) (n : ℕ) : 0 ≤ radius F n := by
  unfold radius half LaunchTest.fine
  positivity [growth_pos F.toDensity]

lemma shift (F : FlowData a T) (n : ℕ) :
    growth F.toDensity * radius F n = half n := by
  rw [radius,mul_div_cancel₀ _ (growth_pos F.toDensity).ne']

structure Fits (C c : ℝ) (n : ℕ) : Prop where
  large : 1 ≤ (n:ℝ)
  room : half n ≤ (c/2)*S.s n
  fit : growth F.toDensity*(C*LaunchPrice.scale n) + C*LaunchPrice.scale n ≤ half n

theorem fits (C : ℝ) (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Fits F S C c n := by
  filter_upwards [eventually_ge_atTop 1,
    S.beats zero_le_one (show (0:ℝ) < 0.499 by norm_num) (1/c),
    Fan.absorb (2*(growth F.toDensity*C+C)) (show -(0.4992:ℝ) < -0.499 by norm_num)]
    with n k h g
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast k
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ cp] at h
  refine ⟨n₁,?_,?_⟩
  · unfold half LaunchTest.fine
    linarith
  · unfold half LaunchTest.fine LaunchPrice.scale
    linarith

lemma layer (r : Fits F S C c n) (cp : 1 ≤ C) :
    LaunchTest.buffer (region F S (c/2) n 1) (region F S c n 1)
      (growth F.toDensity*(C*LaunchPrice.scale n)) := by
  have h : 0 ≤ C*LaunchPrice.scale n := by
    unfold LaunchPrice.scale
    positivity
  intro z hz w g
  obtain ⟨u,hu,hz⟩ := hz
  refine ⟨u,hu,(dist_triangle w z u).trans ?_⟩
  norm_num only [Nat.cast_one,one_mul] at hz ⊢
  linarith [r.fit,r.room]

end
end CoulombR12.LaunchRules
