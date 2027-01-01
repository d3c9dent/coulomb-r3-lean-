import CoulombR12.TriangleDetails.Far
import CoulombR12.RepeatMeasure.Signed

/-! The complete rough pin law, including its position probability and any fixed logarithmic prefactor. The observation path remains fixed as time is integrated. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TriangleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Orbit
open Returns Probe Exceptional
open CoulombR3.Section2.Background
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open LaunchTest (fine tolerance)
open scoped RealInnerProductSpace
attribute [local irreducible] Density.move
variable {n : ℕ} {a T C N L r p q R Q D c d s t : ℝ} {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {X Y : ℝ → PhasePoint} {Z : ℝ → R3} {P : GroupSystem n} {i j k : Fin n}

lemma price (T C r : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (C * Real.log (n:ℝ)^r) * ENNReal.ofReal (prefactor T * rate n) ≤
      ENNReal.ofReal ((n:ℝ)^(-Fan.η/1000)) := by
  filter_upwards [(OrdinaryPins.long (C*prefactor T) r).bound zero_lt_one] with n h
  have fn : 0 ≤ prefactor T := zero_le_one.trans (le_max_right ..)
  have rn : 0 ≤ rate n := by unfold rate; positivity
  rw [←ENNReal.ofReal_mul' (mul_nonneg fn rn)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),one_mul] at h
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((Real.le_norm_self _).trans h)
  exact le_of_eq (by unfold rate; ring)

theorem integrated (F : FlowData a T) (C r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {W : Weights} {S : Threshold W (Initial.law F.extended)}
      {c d D : ℝ} (chk : Comparison.Check F S c d D 0 n) (m : ℕ)
      {R : ℝ}, 0 < R → ∀ {μ : Measure R3}, IsProbabilityMeasure μ →
      ∀ {ρ : Measure RoughPin}, ρ ≤ ENNReal.ofReal (C * Real.log (n:ℝ)^r) •
        FreePin.ref a T R μ →
      ∀ {X : ℝ → PhasePoint}, Continuous X → ∀ (x : R3) (Z : ℝ → R3) {p : ℝ}, p ≤ fine n →
      ρ (Fork.launch ⁻¹' (FineGate.gate chk m).fixedHit X x Z p ∩ Route.phys T) ≤
        ENNReal.ofReal ((n:ℝ)^(-Fan.η/1000)) := by
  filter_upwards [price T C r,eventually_gt_atTop (0:ℕ)] with
    n h nn W S c d D chk m R rp μ pr ρ b X xc x Z p cp
  have np : 0 < (n:ℝ) := by exact_mod_cast nn
  have f := far chk m np rp xc x Z cp
  have := Fork.velocity_finite rp
  have l : Fork.law T R ≤ volume.prod (roughPinVelocityLaw R) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  refine (Measure.le_iff'.mp b _).trans ?_
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_right ((RepeatMeasure.project rp a T μ _).trans
    ((Measure.le_iff'.mp l _).trans f)) _).trans h

end
end CoulombR12.TriangleDetails
