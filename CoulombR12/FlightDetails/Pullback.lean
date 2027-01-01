import CoulombR12.FlightDetails.PicardField

/-! Backward bound with the integral in time of the actual spatial supremum, using the six dimensional Euclidean norm. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.InitialWindow
open Box Jet
variable {g : ℝ → PhasePoint → ℝ} {D B : ℝ}

local instance : ContinuousSMul ℝ E6 := csm E6

theorem pullback (h : Box R L T g) (l : L ≤ C)
    (j : ∀ r ∈ Icc 0 T, C11.Reg D C (g r)) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖lift ((h.flow ht).atPhase z 0 - (h.flow ht).atPhase w 0)‖ ≤
      ‖lift (z-w)‖ * Real.exp (∫ s in (0:ℝ)..t, 1+size g s) := by
  let U := h.flow ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hw : IntervalIntegrable (fun s => 1+size g s) volume 0 t := by
    apply intervalIntegrable_const.add
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (integrable h l j (ht.1.trans ht.2)).mono_set sub
  let b (r : ℝ) := ‖lift (U.atPhase z r - U.atPhase w r)‖
  have cb : ContinuousOn b (Icc 0 t) :=
    (lift.continuous.comp_continuousOn
      (((U.continuousOn z).sub (U.continuousOn w)).mono sub)).norm
  apply reverse_bound ht.1 (norm_nonneg (lift (z-w))) hw
    (fun r hr => add_nonneg zero_le_one ((norm_nonneg _).trans (controls h l j (sub hr) 0))) cb
  intro s hs
  have d := uIcc_subset_Icc ht (sub hs)
  have ix := ((h.vi _ (U.continuousOn z)).mono_set d).intervalIntegrable (a:=t) (b:=s)
  have iy := ((h.vi _ (U.continuousOn w)).mono_set d).intervalIntegrable (a:=t) (b:=s)
  have i := ix.sub iy
  unfold b
  rw [U.equation z s (sub hs),U.equation w s (sub hs),add_sub_add_comm,
    ← intervalIntegral.integral_sub ix iy,map_add,← lift.intervalIntegral_comp_comm i]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [uIoc_of_ge hs.2,intervalIntegral.integral_of_le hs.2]
  have k := lift.integrable_comp i.def'
  rw [uIoc_of_ge hs.2] at k
  have u : Ioc s t ⊆ Icc 0 t := fun _ hr => ⟨hs.1.trans hr.1.le,hr.2⟩
  have im := hw.mul_continuousOn (by rw [uIcc_of_le ht.1]; exact cb)
  exact setIntegral_mono_on k.norm
    (im.def'.mono_set (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Ioc_left hs.1))
    measurableSet_Ioc (fun r hr => phase h l j (sub (u hr)) _ _)

end
end CoulombR12.FlightDetails
