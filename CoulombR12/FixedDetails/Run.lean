import CoulombR12.FixedDetails.Lower

/-! The second derivative estimate holds on the interior. The continuous expression used to integrate it extends to both physical endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open scoped Interval RealInnerProductSpace
variable {B : IntervalBackground} {N s t C τ a b L : ℝ} {X : ℝ → Pair} {x : Pair}
set_option synthInstance.maxSize 8192

structure Motion (B : IntervalBackground) (N L : ℝ) (X : ℝ → Pair) : Prop where
  np : 0 < N
  c : ContinuousOn X (Icc 0 B.T)
  pos : ∀ t ∈ Icc 0 B.T, 0 < ‖sep (X t)‖
  eq : ∀ t ∈ Icc 0 B.T, DifferentialOnInterval B N X t
  cap : ∀ t ∈ Icc 0 B.T, ‖X t‖ ≤ L

theorem run (i : Init N C x) (hs : s ∈ Icc 0 B.T) :
    Motion B N (C+2*capOnInterval B C) (runOnInterval B N C s x) := by
  have g := run_approxOnInterval i (le_refl B.T) hs
  exact ⟨i.pn,g.c,g.nz,fun _ h => exact_runOnInterval i hs h,
    fun _ h => bounded_runOnInterval i hs h⟩

theorem radial (h : Motion B N L X) (ht : t ∈ Ioo 0 B.T) :
    2/(N*‖sep (X t)‖^2) - 2*B.Emax ≤ deriv (deriv (fun u => ‖sep (X u)‖)) t := by
  have hc := Ioo_subset_Icc_self ht
  have v : HasDerivAt (deriv (fun r => ‖sep (X r)‖)) (accel B N X t) t := by
    refine (second (h.eq _ hc) (h.pos _ hc)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
    exact (velocity (h.eq _ hy) (h.pos _ hy)).deriv
  rw [v.deriv]
  exact lower B h.np (h.pos _ hc)

lemma speed (h : Motion B N L X) (ht : t ∈ Icc 0 B.T) : |speedR X t| ≤ 2*L := by
  refine (speed_bound (h.pos _ ht)).trans ((norm_sub_le ..).trans ?_)
  rw [two_mul]
  exact add_le_add ((norm_snd_le _).trans ((norm_fst_le _).trans (h.cap _ ht)))
    ((norm_snd_le _).trans ((norm_snd_le _).trans (h.cap _ ht)))

lemma continuous (h : Motion B N L X) : ContinuousOn (accel B N X) (Icc 0 B.T) := by
  have c : ContinuousOn (fun r => sep (X r)) (Icc 0 B.T) := h.c.fst.fst.sub h.c.snd.fst
  have v : ContinuousOn (fun r => vel (X r)) (Icc 0 B.T) := h.c.fst.snd.sub h.c.snd.snd
  have d := drift_contOnInterval h.c (le_refl B.T) h.pos N
  have g := d.fst.sub d.snd
  exact ((((v.norm.pow 2).mul (c.norm.pow 2)).sub ((c.inner (𝕜:=ℝ) v).pow 2)).div
    (c.norm.pow 3) (fun r hr => pow_ne_zero _ (h.pos r hr).ne')).add
      ((c.inner (𝕜:=ℝ) g).div c.norm fun r hr => (h.pos r hr).ne')

end
end CoulombR12.FixedDetails
