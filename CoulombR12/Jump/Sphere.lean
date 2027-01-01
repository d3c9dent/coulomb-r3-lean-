import CoulombR12.Fork.Pins
import CoulombR3.Section2.RoughSO3

/-! The Haar orbit of one fixed large jump, tested against a velocity ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}

theorem ball (h : δ^6 ≤ ‖j‖) (dp : 0 < δ) (pn : 0 ≤ p) (v : R3) :
    haar {g | dist (matrix g j) v ≤ p} ≤ ENNReal.ofReal (1024 / δ^12 * p^2) := by
  let μ := Measure.map (fun g => matrix g j) haar
  have hμ : IsProbabilityMeasure μ := ⟨by unfold μ; rw [Measure.map_apply (orbit j) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨hs,ht⟩ := roughRotation_orbit haar (fun g u => matrix g u)
    (fun _ _ _ => rfl) iso (fun g => map_zero (matrix g)) transitive j (orbit j)
  have a : 0 < ‖j‖ := lt_of_lt_of_le (by positivity) h
  have u := roughSphere_ball (μ:=μ) a hs ht v pn
  have b : μ.real univ = 1 := by simp
  have d : δ^12 ≤ ‖j‖^2 := by
    rw [show (12:ℕ) = 6*2 from rfl,pow_mul]
    gcongr
  rw [b,mul_one] at u
  change haar ((fun g => matrix g j) ⁻¹' closedBall v p) ≤ _
  rw [← Measure.map_apply (orbit j) measurableSet_closedBall]
  exact u.trans (ENNReal.ofReal_le_ofReal (by gcongr))


end
end CoulombR12.Jump
