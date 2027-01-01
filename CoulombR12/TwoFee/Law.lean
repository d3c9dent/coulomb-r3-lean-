import CoulombR12.TwoFee.Chord
import CoulombR12.Volume.Time

/-! The retained density is exactly the normalized prefix measure on either side of zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TwoChords.Paper (realPhase)
variable {U : GroupSystem n} {i j₁ : Fin n} {e : LocalEdge U}
    {B : VlasovBackground} {G : Graph.Settings}

def pulse (B : VlasovBackground) (G : Graph.Settings) (e : LocalEdge U) (t : ℝ) :=
  ENNReal.ofReal ((PairKernel.mass B G e)⁻¹) *
    Volume.density B G.Tbar G.A (fun _ => U.t₁) e.left e.right (history U 0,t)

lemma pulse_m (np : 0 < (n:ℝ)) (B : VlasovBackground)
    (G : Graph.Settings) (e : LocalEdge U) : Measurable (pulse B G e) :=
  measurable_const.mul
    ((Volume.density_meas np B G.Tbar G.A measurable_const e.left e.right).comp
      (measurable_const.prodMk measurable_id))

lemma pulse_fin (B : VlasovBackground) (G : Graph.Settings) (e : LocalEdge U) (t : ℝ) :
    pulse B G e t ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Volume.density_fin _ _ _ _ _ _ _)

lemma pulse_eq (h : Physical U) (u : U.t₁ ≤ 1) (t₁ : t ≤ U.t₁) :
    pulse B G e t = normalized n B.T G.Tbar G.A U.t₁ (PairKernel.mass B G e) t
      (realPhase U e.left e.right t) := by
  have m : 0 ≤ PairKernel.mass B G e := measureReal_nonneg
  rw [pulse,Volume.density,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr m),
    samplePin,motion_true h u _ t₁]
  rfl

lemma pulse_law (h : Physical U) (u : U.t₁ ≤ 1) (B : VlasovBackground)
    (G : Graph.Settings) (e : LocalEdge U) :
    volume.withDensity (pulse B G e) =
      ENNReal.ofReal ((PairKernel.mass B G e)⁻¹) • e.omega B.T G.Tbar G.A := by
  rw [LocalEdge.omega,←Volume.time_measure h u B G.Tbar G.A
    (τ:=fun _ => U.t₁) rfl,←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma pulse_unit (h : Physical U) (u : U.t₁ ≤ 1) (m : 0 < PairKernel.mass B G e) :
    (volume.withDensity (pulse B G e)) Set.univ = 1 := by
  let y := e.omega B.T G.Tbar G.A Set.univ
  change 0 < y.toReal at m
  obtain ⟨p,q⟩ := ENNReal.toReal_pos_iff.mp m
  rw [pulse_law h u,smul_apply,smul_eq_mul]
  change ENNReal.ofReal (y.toReal)⁻¹ * y = 1
  rw [ENNReal.ofReal_inv_of_pos m,ENNReal.ofReal_toReal q.ne,ENNReal.inv_mul_cancel p.ne' q.ne]

end
end CoulombR12.TwoFee
