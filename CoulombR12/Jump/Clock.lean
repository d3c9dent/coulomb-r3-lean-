import CoulombR12.Jump.Average
import CoulombR12.Route.Signed

/-! The time marginal of a retained hard reference, and the variational bad-time cost after disintegrating only this coordinate. -/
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
variable {ν : Measure RoughPin} {E : Set (R3 × RoughPin)} {W B : ℝ≥0∞}
variable {m : Measure R3} [IsProbabilityMeasure m]

def Clock (ν : Measure RoughPin) (W : ℝ≥0∞) :=
  ν.map Prod.fst ≤ W • (volume : Measure ℝ)

theorem clock_of (rp : 0 < R) (h : ν ≤ B • FreePin.ref a T R m) :
    Clock ν (B * ENNReal.ofReal (Route.size R)) := by
  have := Fork.velocity_finite rp
  apply Measure.le_iff.mpr
  intro I j
  rw [Measure.map_apply measurable_fst j]
  have u := h (I ×ˢ (univ ×ˢ univ : Set (R3 × R3)))
  rw [smul_apply,smul_eq_mul,FreePin.ref,Measure.prod_prod,Measure.prod_prod,measure_univ,
    one_mul] at u
  rw [smul_apply,smul_eq_mul,mul_assoc,mul_comm (ENNReal.ofReal (Route.size R))]
  rw [show (Prod.fst ⁻¹' I : Set RoughPin) = I ×ˢ (univ ×ˢ univ : Set PhasePoint) by ext; simp]
  exact u.trans (mul_le_mul_right (mul_le_mul' (Measure.restrict_le_self I)
    (roughPinVelocityLaw_total rp)) _)

theorem Clock.cost (h : Clock ν W) {S : Set ℝ} (j : MeasurableSet S) :
    ν (Prod.fst ⁻¹' S) ≤ W * volume S := by
  rw [← Measure.map_apply measurable_fst j]
  exact h S

def critical (k : Fork.Leg P) (δ : ℝ) :=
  {y : R3 × RoughPin | (y.2.1,y.1) ∈ Fork.critical k (2*δ)}

lemma crit_meas (k : Fork.Leg P) (δ : ℝ) : MeasurableSet (critical k δ) :=
  (Fork.critical_meas k _).preimage (measurable_snd.fst.prodMk measurable_fst)

theorem crit_cost [IsFiniteMeasure ν] (f : Fork.BadLength P C) (h : Clock ν W)
    (k : Fork.Leg P) (dp : 0 < δ) (rp : 0 < R) :
    ((roughPinVelocityLaw R).prod ν) (critical k δ) ≤
      W*(ENNReal.ofReal (C*(2*δ))*ENNReal.ofReal (Route.size R)) := by
  have := Fork.velocity_finite rp
  let μ := ν.map Prod.fst
  have t : MeasurePreserving (fun z : R3 × RoughPin => (z.2.1,z.1))
      ((roughPinVelocityLaw R).prod ν) (μ.prod (roughPinVelocityLaw R)) :=
    ((show MeasurePreserving Prod.fst ν μ from ⟨measurable_fst,rfl⟩).prod
      (MeasurePreserving.id _)).comp Measure.measurePreserving_swap
  have m : μ.prod (roughPinVelocityLaw R) ≤ W • (volume.prod (roughPinVelocityLaw R)) := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono h le_rfl
  unfold critical
  change ((roughPinVelocityLaw R).prod ν) ((fun z => (z.2.1,z.1)) ⁻¹' Fork.critical k (2*δ)) ≤ _
  rw [t.measure_preimage (Fork.critical_meas _ _).nullMeasurableSet]
  exact (m _).trans (mul_le_mul_right ((f k _ (by positivity) _).trans
    (mul_le_mul_right (roughPinVelocityLaw_total rp) _)) _)


end
end CoulombR12.Jump
