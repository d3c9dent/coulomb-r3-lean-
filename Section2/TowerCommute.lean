import CoulombR3.Section2.TowerTime
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable {T R : ℝ} {f d : ℝ → PhasePoint → Y}
theorem time_box (hT : 0 < T) (b : CompactJet R C T f) (e : DT T f d)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) :
    ∃ M, CompactJet R M T d := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have supp (t) (ht : t ∈ Icc 0 T) (z) (hz : d t z ≠ 0) : ‖z‖ ≤ R := by
    by_contra! hn
    have H : ContinuousOn (fun r => d r z) (Icc 0 T) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,trivial⟩)
    have eq : EqOn (fun r => d r z) (fun _ => 0) (Ioo 0 T) := by
      intro r hr
      have he : (fun u => f u z) =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
        exact by_contra fun ne => (not_le.mpr hn) (b.supp u (Ioo_subset_Icc_self hu) z ne)
      exact (e r hr z).unique ((hasDerivAt_const r (0:Y)).congr_of_eventuallyEq he)
    rw [← closure_Ioo hT.ne] at H ht
    have := mem_closure_iff_nhdsWithin_neBot.mp ht
    exact hz (tendsto_nhds_unique ((H t ht).mono subset_closure).tendsto
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr => (eq hr).symm)))
  refine ⟨max A 0,le_max_right ..,hc,?_,supp⟩
  intro t ht z
  by_cases hz : d t z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hA (t,z) ⟨ht,mem_closedBall_zero_iff.mpr (supp t ht z hz)⟩).trans (le_max_left ..)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem slice {u : ℝ → X → Y} (h : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ)) (x : X) :
    ContinuousOn (fun t => u t x) (Icc 0 T) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,trivial⟩)

omit [NormedSpace ℝ X] in
theorem primitive_time [FiniteDimensional ℝ Y] {u v : ℝ → X → Y}
    (hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) (e : DT T u v)
    {t} (ht : t ∈ Icc 0 T) (x : X) :
    u t x = u 0 x + ∫ r in (0:ℝ)..t, v r x := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((slice hu x).mono sub)
    (fun r hr => e r ⟨hr.1,hr.2.trans_le ht.2⟩ x)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact (slice hv x).mono sub))]
  abel

theorem commute [FiniteDimensional ℝ Y] (b : CompactJet R C T f)
    (a : CompactJet R M T d) (e : DT T f d) (hf : S 1 T f) (hd : S 1 T d) :
    DT T (fun t => fderiv ℝ (f t)) (fun t => fderiv ℝ (d t)) := by
  rw [S] at hf hd
  obtain ⟨B,j⟩ := derivative_box a (fun r hr x => (hd.2.1 r hr x).hasFDerivAt) hd.2.2.cont
  intro t ht x
  have ht' := Ioo_subset_Icc_self ht
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht'.1.trans ht'.2⟩
  have hJ := Icc_mem_nhds ht.1 ht.2
  have hi : IntegrableOn (fun r => fderiv ℝ (d r) x) (Icc 0 T) volume := (slice j.cont x).integrableOn_Icc
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have ii : IntervalIntegrable (fun r => fderiv ℝ (d r) x) volume 0 t :=
    ContinuousOn.intervalIntegrable ((slice j.cont x).mono (uIcc_subset_Icc h0 ht'))
  have hh := intervalIntegral.integral_hasDerivAt_right ii hm ((slice j.cont x).continuousAt hJ)
  refine (hh.const_add (fderiv ℝ (f 0) x)).congr_of_eventuallyEq ?_
  filter_upwards [hJ] with r hr
  have eq : f r = fun y => f 0 y + ∫ v in (0:ℝ)..r, d v y :=
    funext (primitive_time b.cont a.cont e hr)
  rw [eq]
  exact (((hf.2.1 0 h0 x).hasFDerivAt.add (Jet.integrateD a.cont
    (fun v hv y => (hd.2.1 v hv y).hasFDerivAt) j.cont j.bd h0 hr x))).fderiv
end
end CoulombR3.Section2.Background.Picard.Tower

