import CoulombR12.RelativeDate.Occupancy

/-! The integrated pin cost is proportional to the relative speed, cancelling the inverse speed in the pin density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

open Returns.Chart (multiplier multiplier_pos multiplier_le)

def Price (P : Density T) (J : Set PhasePoint) (d C B U τ : ℝ) (n : ℕ) :=
  ∀ H : Force T, H.cost ≤ 1 → ∀ p q Q : ℝ, 0 < p → p ≤ B → (n:ℝ)^(-(1:ℝ)) ≤ q →
    q ≤ Q → volume (Test P H J d (C*p) q (2*U*Q)) ≤
      ENNReal.ofReal (unitBallVolumeR3*p^3*((n:ℝ)^τ*q^2*multiplier H q)*Q)

theorem priced (h : Returns.returnCondition W P) (S : Threshold W μ)
    (dp : 0 < d) (D : ℝ) (cp : 0 < C) (bp : 0 < B) (up : 0 < U) (tp : 0 < τ) (c₁ : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
      Buffered S c n K → Price P K d C B U τ n := by
  obtain ⟨R,rp,g⟩ := speed P D
  filter_upwards [one_extra_dates h S rp (half_pos dp) (show 0 ≤ 2*(C*B) by positivity)
    (half_pos tp) one_pos c₁,Returns.absorb_constant (64*C^3/delay d U) tp,
    eventually_gt_atTop (0:ℕ)] with n y a hn K k b m H u p q Q pp pl l e
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le l
  obtain ⟨i,t⟩ := occupancy (g H u K b) up dp (mul_pos cp pp) qp e k.measurableSet
  have w := y K k m H (2*(C*p)) (2*q) (by positivity) (by gcongr) (l.trans (by linarith))
  rw [← ENNReal.ofReal_toReal i]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (qp.trans_le e)).mp
  apply divide (delay_pos dp up) qp pp Returns.Overlap.unit_pos.le (multiplier_pos H qp).le _ a
  rw [←mul_div_assoc, mul_div_right_comm, mul_div_assoc]
  refine t.trans (w.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (multiplier_le H qp)
    (by positivity)) (by positivity [Returns.Overlap.unit_pos])

end
end CoulombR12.RelativeDate
