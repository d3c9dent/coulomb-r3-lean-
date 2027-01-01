import CoulombR12.ShortFlow.Mixed
import CoulombR12.OneKernel.Track
import CoulombR3.Section3.SpreadPoint

/-! Normalize a pair of unforced signed flights by the phase distance at a chosen time. The velocity variation then has a uniform bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeDwell
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast gain gp travel_bound)
open ShortFlow (path slope path_eq)
open OneKernel (Track)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t l r d p q u v C E D L R K : ℝ} {F : FlowData a T}
  {x y z w : PhasePoint} {I : Set ℝ}

def coeff (F : FlowData a T) := 1+gain F
def size (F : FlowData a T) (s : ℝ) (x y : PhasePoint) := ‖coast F s x - coast F s y‖

lemma one (F : FlowData a T) : 1 ≤ coeff F :=
  le_add_of_nonneg_right (gp F).le
lemma pos (F : FlowData a T) : 0 < coeff F := zero_lt_one.trans_le (one F)
lemma ab (F : FlowData a T) : -a ≤ T := (CycleLocal.zero_mem F).1.trans F.origin.2

lemma transfer (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) :
    size F t x y ≤ coeff F * size F s x y :=
  (travel_bound F hs ht x y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

def normal (F : FlowData a T) (d : ℝ) (x y : PhasePoint) (t : ℝ) : PhasePoint :=
  d⁻¹ • path F x y (projIcc (-a) T (ab F) t)

lemma normal_at (ht : t ∈ Icc (-a) T) :
    normal F d x y t = d⁻¹ • (coast F t x-coast F t y) := by
  rw [normal,projIcc_of_mem _ ht]
  exact congrArg (d⁻¹ • ·) (path_eq F ht x y)

lemma step (d : ℝ) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) :
    normal F d x y t-normal F d x y s = ∫ u in s..t, d⁻¹ • slope F x y u := by
  rw [normal,normal,projIcc_of_mem _ ht,projIcc_of_mem _ hs,←smul_sub,
      intervalIntegral.integral_smul]
  exact congrArg (d⁻¹ • ·) ((ShortFlow.short F x y).2.2 _ hs _ ht)

lemma position (d : ℝ) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) :
    (normal F d x y t).1-(normal F d x y s).1 = ∫ u in s..t, (normal F d x y u).2 := by
  let f := ContinuousLinearMap.fst ℝ R3 R3
  have h := uIcc_subset_Icc hs ht
  have i : IntervalIntegrable (fun u => d⁻¹ • slope F x y u) volume s t :=
    ((ShortFlow.short F x y).2.1.mono_set h).intervalIntegrable.smul d⁻¹
  change f (normal F d x y t-normal F d x y s) = _
  rw [step d hs ht,←f.intervalIntegral_comp_comm i]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [normal,projIcc_of_mem _ (h hu)]
  rfl

lemma velocity (hs : s ∈ Icc (-a) T) (hl : l ∈ Icc (-a) T) (hr : r ∈ Icc (-a) T)
    (dp : 0 < size F s x y) (order : l ≤ r) :
    dist (normal F (size F s x y) x y r).2 (normal F (size F s x y) x y l).2 ≤
      F.M*coeff F*(r-l) := by
  let f := ContinuousLinearMap.snd ℝ R3 R3
  let d := size F s x y
  have h := uIcc_subset_Icc hl hr
  have i : IntervalIntegrable (fun u => d⁻¹ • slope F x y u) volume l r :=
    ((ShortFlow.short F x y).2.1.mono_set h).intervalIntegrable.smul d⁻¹
  rw [dist_eq_norm]
  change ‖f (normal F d x y r-normal F d x y l)‖ ≤ _
  rw [step d hl hr,←f.intervalIntegral_comp_comm i,←abs_of_nonneg (sub_nonneg.mpr order)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro t ht
  have g := h (uIoc_subset_uIcc ht)
  have z : ‖(slope F x y t).2‖ ≤ F.M*(coeff F*d) := by
    refine (F.field.value_lipschitz t _ _).trans (mul_le_mul_of_nonneg_left ?_ F.pos)
    refine (norm_fst_le (path F x y t)).trans ?_
    rw [path_eq F g]
    exact transfer hs g
  change ‖d⁻¹ • (slope F x y t).2‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),inv_mul_le_iff₀ dp]
  exact z.trans_eq (by ring)

end
end CoulombR12.FreeDwell
