import CoulombR12.CycleIntegral.Forced
import CoulombR3.Section3.SpreadBridge

/-! Preserve the drift restriction while estimating the ordinary pin density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume
open Spread (Sample Limited tall fee atom PairBin px qx Bin bin)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {N T a s t c A R H p q u v C d : ℝ}
  {z : PhasePoint} {j : RoughPin} {ρ : RoughPin → ℝ≥0∞} {w : ℝ≥0∞}

structure Window (N R H p q : ℝ) (j : RoughPin) (w : ℝ≥0∞) : Prop where
  pos : Limited N p
  vel : Limited N q
  pmax : p ≤ tall R
  qmax : q ≤ tall R
  drift : trueTime p q j.1
  box : j.2 ∈ Lag.box ((R+4)*p) ((R+4)*q)
  bound : w ≤ ENNReal.ofReal (H/(p^3*q))

def Fits (N R T a H : ℝ) (ρ : RoughPin → ℝ≥0∞) :=
  ∀ j, ρ j ≠ 0 → j.1 ∈ Icc (-a) T ∧ ∃ p q, Window N R H p q j (ρ j)

lemma measured (h : Sample N c R T a A) (m : z ∈ FreePin.phase N c R)
    (rt : rate N a (blockLen T N) A s (t,z) ≠ 0) (l : s ≤ T) :
    t ∈ Icc (-a) T ∧ Window N R (fee N T a A R) ‖z.1‖ (TreeVolume.scale N z)
      (t,Restoration.castPin t z) (rate N a (blockLen T N) A s (t,z)) := by
  obtain ⟨b,i⟩ := h.actual m rt l
  have v := Spread.physical_mark h.big h.rad h.min m
  refine ⟨b,i.pos,i.vel,m.2.1.trans (by linarith [h.height]),i.cap,?_,i.box,i.bound⟩
  intro n
  obtain ⟨_,d⟩|o := supported rt h.stop
  · simp only [min_eq_left n.le] at d
    exact (le_div_iff₀ v.qp).mp (d.trans (min_le_right ..))
  exact (n.not_ge o.1.le).elim

lemma basic (h : Sample N c R T a A) :
    Fits N R T a (fee N T a A R) (free N c R a T A) := by
  rintro ⟨t,z⟩ f
  have v := show Restoration.castPin t (pre (t,z)).2 = z by simp [pre,Restoration.castPin]
  unfold free at *
  split at f
  next m =>
    rw [ite_eq_left m]
    obtain ⟨l,q⟩ := measured h (s:=T) (t:=t) m f le_rfl
    rw [v] at q
    exact ⟨l,_,_,q⟩
  contradiction

end
end CoulombR12.CycleDensity
