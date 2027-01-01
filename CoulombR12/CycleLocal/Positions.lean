import CoulombR12.CycleLocal.Shear

/-! Full-rank short-time estimate at the two absolute observation times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLocal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}

def atTwo (U : Motion) (s t : ℝ) (z : PhasePoint) := ((U s z).1,(U t z).1)

lemma atTwo_m (P : Density T) (H : Force T) (s t : ℝ) :
    Measurable (atTwo (orbit P H) s t) :=
  ((orbit_m P H).comp (measurable_const.prodMk measurable_id)).fst.prodMk
    ((orbit_m P H).comp (measurable_const.prodMk measurable_id)).fst

theorem positions (F : FlowData a T) (H : Force T)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (dp : 0 < d) (lo : d ≤ |t-s|) (hi : |t-s| ≤ Local.localTime F.toDensity.M)
    {A B : Set R3} (m : MeasurableSet A) (n : MeasurableSet B) :
    volume (atTwo (orbit F.toDensity H) s t ⁻¹' (A ×ˢ B)) ≤ ENNReal.ofReal (((14/15:ℝ)*d)⁻¹ ^ 3) *
      (volume A * volume B) := by
  let g := (A ×ˢ B).indicator (1 : R3 × R3 → ℝ≥0∞)
  have mg : Measurable g := measurable_one.indicator (m.prod n)
  have ne : t ≠ s := sub_ne_zero.mp (abs_pos.mp (dp.trans_le lo))
  have z := Local.two_time_lintegral_le F.toDensity (zero_mem F) hs ht ne hi (extInt H)
    (μ:=volume) (C:=1) (by simp) zero_le_one mg
  have a : (∫⁻ z, g (atTwo (orbit F.toDensity H) s t z)) ≤ ENNReal.ofReal (((14/15:ℝ)*|t-s|)⁻¹ ^ 3) *
      (∫⁻ x, ∫⁻ y, g (x,y)) := by
    simp only [atTwo,orbit_eq F H hs,orbit_eq F H ht,one_mul] at z ⊢
    exact z
  rw [← lintegral_prod g mg.aemeasurable] at a
  have h : ∫⁻ z, g (atTwo (orbit F.toDensity H) s t z) = volume (atTwo (orbit F.toDensity H) s t ⁻¹' (A ×ˢ B)) := by
    rw [← lintegral_indicator_one ((m.prod n).preimage (atTwo_m F.toDensity H s t))]
    exact lintegral_congr fun z => (indicator_comp_right (g:=(1 : R3 × R3 → ℝ≥0∞))
      (s:=A ×ˢ B) (x:=z) (atTwo (orbit F.toDensity H) s t)).symm
  unfold g at a h
  rw [h,lintegral_indicator_one (m.prod n),Measure.prod_prod] at a
  exact a.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left lo (by norm_num))) 3)) _)



end
end CoulombR12.CycleLocal
