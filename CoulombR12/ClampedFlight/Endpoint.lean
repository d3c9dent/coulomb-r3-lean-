import CoulombR12.ClampedFlight.Comparison

/-! Endpoint estimate after cycle:eff or integral:backward. The comparison force can have either sign. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

open ClampedField
variable {σ H : ℝ} {P : ClampedField.Scale} {y u : R3} {a₀ : 0 ≤ H} {h : P.small ≤ 1/4}

theorem endpoint (hs : σ ∈ Icc 0 H) (ht : t ≤ H) (hL : 0 ≤ L)
    (Z : RoughLeg (uIcc σ t) field force) (Y : RoughLeg (uIcc σ t) field 0)
    (hLip : ∀ r ∈ uIcc σ t, ∀ x y, ‖field r x - field r y‖ ≤ L * ‖x - y‖)
    (branch : force = (fun r => P.B a₀ y h σ r u) ∨
      force = (fun r => -P.B a₀ y h σ r u))
    (same : Z.x σ = Y.x σ) (effect : Z.v σ + (∫ r in σ..t, force r) = Y.v σ) :
    let R := (P.moment σ + P.moment (H-σ)) * Real.exp (|t-σ| * (1+L))
    (∀ r ∈ uIcc σ t, ‖Z.x r - Y.x r‖ ≤ R) ∧
    ‖Z.x t-Y.x t‖ + ‖Z.v t-Y.v t‖ ≤ R := by
  have i := integrable P a₀ y h σ u (min σ t) (max σ t)
  have e : IntegrableOn force (uIcc σ t) := by
    rcases branch with rfl|rfl
    · exact i
    exact i.neg
  have p : ∀ r, ‖force r‖ = ‖P.B a₀ y h σ r u‖ := by
    rcases branch with rfl|rfl
    · intro; rfl
    intro;exact norm_neg _
  have b := charge hs ht p
  have d : 0 ≤ P.moment σ + P.moment (H-σ) :=
    (integral_nonneg (fun r => mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans b
  have z := ends hL d le_rfl Z Y e hLip b
    (by rw [same,effect,sub_self,sub_self,norm_zero,zero_add])
  simp only [zero_add] at z
  refine ⟨fun r hr => (le_add_of_nonneg_right (norm_nonneg _)).trans (z r hr),?_⟩
  simpa only [intervalIntegral.integral_same,add_zero] using z t right_mem_uIcc

end
end CoulombR12.ClampedFlight
