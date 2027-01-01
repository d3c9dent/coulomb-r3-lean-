import CoulombR12.CycleVisit.Pay
import CoulombR3.Section3.SpreadSliding

/-! Across zero, the change of the position discrepancy still costs time times the velocity discrepancy. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleShift
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Sync PinMoment Repeat TreeVolume Restoration
open CycleVisit (coast gain gp)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {n : ℕ} {P : GroupSystem n} {a T s t W C x r : ℝ}
    {F : FlowData a T} {i : Fin n} {Z : PhasePoint}

def sep (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (Z : PhasePoint) (t : ℝ) :=
  coast F t Z - actual P i t

lemma coast_at (F : FlowData a T) (Z : PhasePoint) (t : ℝ) :
    coast F t Z = castPin t (coast F (pin t) Z) := by
  rcases lt_or_ge t 0 with h|h
  · rw [pin,max_eq_right h.le,CycleVisit.initial,coast,CycleLocal.drift _ _ h,
      castPin,min_eq_left h.le]
    rfl
  simp [pin,max_eq_left h,castPin,min_eq_right h]

lemma sep_at :
    sep F P i Z t = castPin t (coast F (pin t) Z - history P (pin t) i) := by
  rw [sep,actual,Kick.cast_sub,←coast_at]

lemma sep_pos (h : 0 ≤ t) : sep F P i Z t = coast F t Z - history P t i := by
  rw [sep_at,pin,max_eq_left h]
  simp [castPin,min_eq_right h]
  rfl

lemma first :
    (sep F P i Z t).1 = ((coast F (pin t) Z).1 - P.x i (pin t)) +
      min t 0 • ((coast F 0 Z).2 - P.v i 0) := by
  rw [sep_at]
  rcases le_total t 0 with h|h
  · rw [pin,max_eq_right h]; rfl
  simp [castPin,history,min_eq_right h]

lemma slide_pos (h : Physical P) (e : P.t₁ ≤ T)
    (b : ∀ t ∈ Icc (-a) P.t₁, ‖sep F P i Z t‖ ≤ W)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖((coast F t Z).1 - P.x i t) - ((coast F s Z).1 - P.x i s)‖ ≤ W*|t-s| := by
  let B := Window.canonical F.toDensity
  let Y := RoughLeg.ofSpatialFlow B (CycleLocal.zero_mem F) (CycleLocal.extInt (0:Returns.Force T)) Z
  have sub : Icc 0 P.t₁ ⊆ Icc (-a) T := Icc_subset_Icc (neg_nonpos.mpr F.ha.le) e
  have u := (Y.continuous_v.mono ((uIcc_subset_Icc hs ht).trans sub)).intervalIntegrable (μ:=volume)
  have vx : ContinuousOn (P.v i) (Icc 0 P.t₁) := by rw [←h.zero]; exact P.hv_cont _
  have j := (vx.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ:=volume)
  have f (x : ℝ) (l : x ∈ Icc 0 P.t₁) : coast F x Z = (Y.x x,Y.v x) :=
    CycleLocal.orbit_eq F _ (sub l) _
  rw [f t ht,f s hs]
  change ‖(Y.x t - P.x i t) - (Y.x s - P.x i s)‖ ≤ _
  rw [sub_sub_sub_comm,Y.x_equation _ (sub hs) _ (sub ht),
    P.hx_int i s (h.zero.symm ▸ hs) t (h.zero.symm ▸ ht),←intervalIntegral.integral_sub u j]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  have g := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
  have m := (norm_snd_le _).trans (b r ⟨(sub g).1,g.2⟩)
  rw [sep_pos g.1,f r g] at m
  exact m

lemma sliding (h : Physical P) (e : P.t₁ ≤ T)
    (b : ∀ t ∈ Icc (-a) P.t₁, ‖sep F P i Z t‖ ≤ W)
    (hs : s ∈ Icc (-a) P.t₁) (ht : t ∈ Icc (-a) P.t₁) :
    ‖(sep F P i Z t).1 - (sep F P i Z s).1‖ ≤ W*|t-s| := by
  have j := slide_pos h e b (s:=pin s) (t:=pin t) ⟨le_max_right ..,max_le hs.2 h.nn⟩
    ⟨le_max_right ..,max_le ht.2 h.nn⟩
  have v := (norm_snd_le _).trans (b 0 ⟨neg_nonpos.mpr F.ha.le,h.nn⟩)
  rw [sep_pos le_rfl] at v
  rw [first,first,add_sub_add_comm,←sub_smul,←Spread.pin_split s t,mul_add]
  refine (norm_add_le ..).trans (add_le_add j ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right v (abs_nonneg _)

end
end CoulombR12.CycleShift
