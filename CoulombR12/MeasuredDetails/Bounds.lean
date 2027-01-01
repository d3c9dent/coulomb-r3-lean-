import CoulombR12.MeasuredDetails.Joint
import CoulombR12.MeasuredDetails.Large

/-! Uniform integrated measured-pin estimate for all polynomial scales and all q over Q. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

open OrdinaryCost (nearby)
variable {S : Threshold W (Initial.law F.extended)}

/-- The implied constant is independent of the pin, its chosen orientation,
the admissible subset, the force and the two radii. -/
theorem measured (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (ret : returnCondition W F.toDensity) (dp : 0 < d) (cp : 1 ≤ C)
    (ap : 0 ≤ A) (rp : 0 < R) (tp : 0 < τ) (dl : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (H : Force T) (o : Bool) (p q Q : ℝ), 0 < p → 0 < Q → Q ≤ R → p ≤ C*Q →
        (n:ℝ)^(-δ) ≤ q → H.cost ≤ C*Q →
      ∀ (E : Set Sample) (f : Sample → ℝ≥0∞), Measurable f →
        (∀ x ∈ E, f x ≤ ENNReal.ofReal (A/(p^3*Q))) →
        (∀ x ∈ E, ‖x.1.1‖ ≤ R ∧ ‖x.1.2‖ ≤ R) →
        (∀ x ∈ E, Allowed F.toDensity H o (nearby F S τ n) d C p q Q x) →
        volume.withDensity f E ≤ ENNReal.ofReal (M*Q^2) ∧
        volume.withDensity f E ≤ ENNReal.ofReal
          (M * (n:ℝ)^τ * q^2 * (1+H.cost/q)^((3:ℝ)/2)) := by
  let M := max 1 (max (mass T A C R) (A*(2*unitBallVolumeR3*C)))
  have m1 : 1 ≤ M := le_max_left ..
  have mp := zero_lt_one.trans_le m1
  have m2 : mass T A C R ≤ M := (le_max_left ..).trans (le_max_right ..)
  have m3 : A*(2*unitBallVolumeR3*C) ≤ M := (le_max_right ..).trans (le_max_right ..)
  have c := zero_lt_one.trans_le cp
  refine ⟨M,mp,?_⟩
  filter_upwards [ready F S ret dp c (mul_pos c rp)
    (show 0 < growth F.toDensity*(1+C) by positivity [growth_pos F.toDensity]) tp dl (mul_pos c rp),
    eventually_ge_atTop 1] with n b hn H o p q Q pp qp qr pq l u E f mf h lim e
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have q₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le n₁) _).trans_le l
  have v := (large F.origin.2 rp.le c ap pp qp mf h lim e).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right m2 (sq_nonneg _)))
  refine ⟨v,?_⟩
  by_cases y : q ≤ C*Q
  · have bq := mul_le_mul_of_nonneg_left qr c.le
    apply (translated b c ap pp (pq.trans bq) qp pq y l (u.trans bq) u mf h e).trans
    apply ENNReal.ofReal_le_ofReal
    have ht := H.cost_nn
    gcongr
  apply v.trans
  apply ENNReal.ofReal_le_ofReal
  have vq := (le_mul_of_one_le_left qp.le cp).trans (le_of_not_ge y)
  have v₁ := Real.one_le_rpow n₁ tp.le
  have v₂ := Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg H.cost_nn q₀.le))
    (by norm_num : (0:ℝ) ≤ 3/2)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) v₂)
  exact mul_le_mul (le_mul_of_one_le_right mp.le v₁) (pow_le_pow_left₀ qp.le vq 2)
    (sq_nonneg _) (by positivity)

end
end CoulombR12.MeasuredDetails
