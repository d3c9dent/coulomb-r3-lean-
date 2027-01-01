import CoulombR12.RelativeDate.Span
import CoulombR12.PinDensity.Law
import CoulombR12.FreeCost.Dyad

/-! Unforced density support controls both the unsheared position and the retained negative-time drift. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

lemma force_width (hr : 1 ≤ R) (g : z ∈ FreePin.phase N c R) :
    ‖z‖ ≤ R * TreeVolume.scale N z := by
  have l : 0 < R := zero_lt_one.trans_le hr
  rw [TreeVolume.scale,FreePin.q,mul_min_of_nonneg _ _ l.le,mul_one,Prod.norm_def]
  refine le_min (max_le g.2.1 g.2.2) (le_trans ?_ (le_mul_of_one_le_left (by positivity) hr))
  exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))

lemma free_point (nn : 3 ≤ N) (lo : (N^2)⁻¹ ≤ c/N) (hr : 1 ≤ R) (l : -1 ≤ u.1)
    (g : free N c R a T M u ≠ 0) :
    width N u ≤ R * ‖(pre u).2.1‖ ∧ scale N u ≤ R * TreeVolume.scale N (pre u).2 := by
  have h : (pre u).2 ∈ FreePin.phase N c R := by
    by_contra e
    simp [free,e] at g
  have rp := zero_lt_one.trans_le hr
  have np : 0 < N := by linarith
  have fp : 0 < ‖(pre u).2.1‖ := (by positivity : 0 < (N^2)⁻¹).trans_le (lo.trans h.1)
  have b := force_width hr h
  have y : ‖u.2.2‖ ≤ R * TreeVolume.scale N (pre u).2 := (norm_snd_le (pre u).2).trans b
  have z : ‖(pre u).2.1‖ ≤ R * TreeVolume.scale N (pre u).2 := (norm_fst_le _).trans b
  have qp : 0 < TreeVolume.scale N (pre u).2 := pos_of_mul_pos_right (fp.trans_le z) rp.le
  have dt : |min u.1 0| * ‖u.2.2‖ ≤ R * ‖(pre u).2.1‖ := by
    rcases le_total 0 u.1 with m|m
    · rw [min_eq_right m,abs_zero,zero_mul];positivity
    have t : (pre u).1 ∈ Icc (-TreeVolume.band N a (pre u).2) 0 := by
      by_contra f
      have b : (pre u).1 ∉ Ioc (0:ℝ) T := fun q => not_lt.mpr m q.1
      simp [free,h,TreeVolume.rate,f,b] at g
    have k : |min u.1 0| ≤ ‖(pre u).2.1‖ / TreeVolume.scale N (pre u).2 := by
      rw [min_eq_left m,abs_of_nonpos m]
      exact (neg_le.mp t.1).trans (min_le_right ..)
    exact (mul_le_mul k y (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  have t : |min u.1 0| ≤ 1 := abs_le.mpr ⟨le_min l (by norm_num),
    (min_le_right ..).trans zero_le_one⟩
  have f := le_mul_of_one_le_left fp.le hr
  exact ⟨max_le ((lo.trans h.1).trans f) (max_le f dt),
    max_le (max_le ((lo.trans h.1).trans z) (max_le z
      ((mul_le_of_le_one_left (norm_nonneg _) t).trans y))) y⟩

end
end CoulombR12.PinRate
