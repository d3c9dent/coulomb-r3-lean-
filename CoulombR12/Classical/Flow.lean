import CoulombR12.Classical.FirstJet
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Jet
variable {C M D : ℝ}


section
variable [FiniteDimensional ℝ X] {T s : ℝ} {f : ℝ → X → X}
omit [FiniteDimensional ℝ X] in
theorem jointValue (h : ∀ t ∈ Icc 0 T, Reg D C (f t))
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) :
    ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply ((hc p.2 p.1 hp.1).tendsto.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  unfold Reg at h
  exact mean (h _ hq.1).df (h _ hq.1).bd _ _

theorem integrate (h : ∀ t ∈ Icc 0 T, Reg D C (f t)) (hs : s ∈ Icc 0 T)
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) (hT : C*T ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Reg D 2 (primitive f s t) := by
  have hi := hs.1.trans hs.2
  have j := C11.jointValue h hc
  have j1 := joint h j hi
  unfold Reg at h
  have hd0 := (h s hs).scale
  have hd1 := zero_le_one.trans hd0
  let d := fun r => fderiv ℝ (f r)
  have hd := integrateD j (fun r hr => (h r hr).df) j1 (fun r hr => (h r hr).bd) hs ht
  have hp := zero_le_one.trans (h s hs).pos
  have hw : C*|t-s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) hp).trans hT
  have sub := uIcc_subset_Icc hs ht
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
      (hg : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ C) : ‖∫ u in s..t, g u‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hg u (sub (uIoc_subset_uIcc hu)))).trans hw
  apply reg (d := fun x => ContinuousLinearMap.id ℝ X + ∫ r in s..t, d r x)
  refine ⟨hd0,by norm_num,fun x => (hasFDerivAt_id x).add (hd x),?_,?_⟩
  · intro x
    exact (norm_add_le ..).trans ((add_le_add ContinuousLinearMap.norm_id_le
      (bound fun u hu => (h u hu).bd x)).trans (by norm_num))
  intro x y
  have ib (z : X) : IntervalIntegrable (fun r => d r z) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact j1.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (ib x) (ib y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)).trans ?_
  rw [mul_right_comm _ ‖x-y‖,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) hd1) (norm_nonneg _)

end
open Box
variable {T R L s : ℝ} {f : ℝ → PhasePoint → ℝ}
theorem flow_good (h : Box R L T f) (hs : s ∈ Icc 0 T)
    (hk : K R L*T ≤ 1/2) (hm : cost 2 M*T ≤ 1)
    (hf : ∀ t ∈ Icc 0 T, Reg D M (vector f t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Reg D 2 (fun x => (h.flow hs).atPhase x t) := by
  have hi := hs.1.trans hs.2
  have H (n : ℕ) : (∀ r ∈ Icc 0 T, Reg D 2 (approx f s n r)) ∧
      ∀ x, ContinuousOn (fun r => approx f s n r x) (Icc 0 T) := by
    induction n with
    | zero => exact ⟨fun _ _ => of_good (Bound.scale (hf s hs)) Jet.identity,fun _ => continuousOn_const⟩
    | succ n ih =>
      have cj (x) := h.vc _ (ih.2 x)
      constructor
      · intro r hr
        apply C11.integrate (f := fun u => vector f u ∘ approx f s n u) _ hs cj hm hr
        intro u hu
        exact reg (C11.compose (ih.1 u hu) (hf u hu))
      · intro x
        have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hi).mpr (h.vi _ (ih.2 x))
        have e := intervalIntegral.continuousOn_primitive_interval' ii
          (uIcc_of_le hi ▸ hs : s ∈ [[(0:ℝ),T]])
        rw [uIcc_of_le hi] at e
        exact continuousOn_const.add e
  apply closedReg (u := fun n => approx f s n t) (fun n => (H n).1 t ht)
  intro x
  let u := (h.flow hs).atPhase x
  have cu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := x)).sub cu)
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB s hs)
  have eq (n : ℕ) (r) (hr : r ∈ Icc 0 T) :
      ‖approx f s n r x-u r‖ ≤ B*(1/2:ℝ)^n := by
    induction n generalizing r with
    | zero => rw [pow_zero,mul_one]; exact hB r hr
    | succ n ih =>
      have sub := uIcc_subset_Icc hs hr
      have ix := ((h.vi _ ((H n).2 x)).mono_set sub).intervalIntegrable (a := s) (b := r)
      have iy := ((h.vi _ cu).mono_set sub).intervalIntegrable (a := s) (b := r)
      change ‖(x + ∫ v in s..r, vector f v (approx f s n v x)) - (h.flow hs).atPhase x r‖ ≤ _
      rw [(h.flow hs).equation x r hr,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub ix iy]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L*(B*(1/2:ℝ)^n)) ?_).trans ?_
      · intro v hv
        have hv' := sub (uIoc_subset_uIcc hv)
        exact (h.vlip v hv' _ _).trans (mul_le_mul_of_nonneg_left (ih v hv') (kp R L).le)
      · have hv := (mul_le_mul_of_nonneg_left
          (show |r-s| ≤ T from abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩)
          (kp R L).le).trans hk
        rw [pow_succ,mul_right_comm,mul_comm (K R L * _),← mul_assoc B]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e : Tendsto (fun n : ℕ => B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact eq n t ht) e
end
end CoulombR12.C11
