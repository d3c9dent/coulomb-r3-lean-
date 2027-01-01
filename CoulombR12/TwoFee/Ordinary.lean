import CoulombR12.TwoFee.Base

/-! The ordinary density and both signs of the actual time mark. -/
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

variable (l : Spread.Sample N c R T a A) (v : Bin N z p q)
    (e : R+4 ≤ E)
include l v e

lemma raw (pt : Spread.Point N R (Spread.fee N T a A R) ‖z.1‖
    (TreeVolume.scale N z) (t,y) w) :
    Test E p q y ∧ w ≤ fee N T a A R * unit p q := by
  have h : 0 < ‖z.1‖ := (Real.rpow_pos_of_pos l.pn _).trans_le pt.pos.1
  have g : 0 < TreeVolume.scale N z := (Real.rpow_pos_of_pos l.pn _).trans_le pt.vel.1
  have d : 0 < E := by linarith [l.rad]
  obtain ⟨i,j⟩ := Lag.box_mem.mp pt.box
  refine ⟨⟨i.trans (mul_le_mul e v.p₁ h.le d.le),j.trans (mul_le_mul e v.q₁ g.le d.le)⟩,?_⟩
  exact pt.bound.trans (scale_up h g (h.trans_le v.p₁) (g.trans_le v.q₁) v.p₂ v.q₂
    (zero_le_one.trans l.paid))

lemma ordinary (nz : TreeVolume.free N c R a T A (t,castPin t z) ≠ 0) :
    Test E p q (castPin t z) ∧
    TreeVolume.free N c R a T A (t,castPin t z) ≤ fee N T a A R * unit p q := by
  rw [TreeVolume.free,pre_cast] at nz ⊢
  split at nz
  next m =>
    rw [ite_eq_left m]
    exact raw l v e (l.actual m nz le_rfl).2
  contradiction

lemma sampled (m : z ∈ FreePin.phase N c R) (s₀ : s ≤ T)
    (nz : rate N a (blockLen T N) A s (t,z) ≠ 0) :
    Test E p q (castPin t z) ∧
    rate N a (blockLen T N) A s (t,z) ≤ fee N T a A R * unit p q :=
  raw l v e (l.actual m nz s₀).2

end
end CoulombR12.TwoFee
