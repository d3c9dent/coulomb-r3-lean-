import CoulombR3.Section2.TowerWindow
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

open Box
variable {R L T s d : ℝ}

/-- A comparison solution needs no second derivatives or field estimates. -/
structure First (T : ℝ) where
  f : ℝ → PhasePoint → ℝ
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,selfField f t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  phaseC : ContinuousOn (uncurry phaseD) (Icc 0 T ×ˢ univ)
  compact : ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R

namespace First
variable (P : First T)

theorem bounds : ∃ R L : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ Box R L T P.f ∧
    ∀ t ∈ Icc 0 T, ∀ z, ‖P.phaseD t z‖ ≤ L := by
  obtain ⟨r,hr⟩ := P.compact
  let R := max 1 r
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (P.fc.mono (prod_mono Subset.rfl (subset_univ _)))
  have j : CompactJet R (max A 0) T P.f := by
    refine ⟨le_max_right ..,P.fc,?_,fun t ht z hz => (hr t ht z hz).trans (le_max_right ..)⟩
    intro t ht z
    by_cases hz : P.f t z = 0
    · rw [hz,norm_zero]; exact le_max_right ..
    exact (hA (t,z) ⟨ht,mem_closedBall_zero_iff.mpr
      ((hr t ht z hz).trans (le_max_right ..))⟩).trans (le_max_left ..)
  obtain ⟨B,hB⟩ := derivative_box j P.phaseDeriv P.phaseC
  let L := max 1 (max (max A 0) B)
  have hl : max A 0 ≤ L := le_max_of_le_right (le_max_left ..)
  have H := Scaled.raiseC hB (show B ≤ L from le_max_of_le_right (le_max_right ..))
  refine ⟨R,L,le_max_left ..,le_max_left ..,⟨Scaled.raiseC j hl,?_⟩,H.bd⟩
  intro t ht z w
  exact Jet.mean (P.phaseDeriv t ht) (H.bd t ht) z w

def c₀ := P.bounds.choose
def cf := P.bounds.choose_spec.choose
theorem hc₀ : 1 ≤ P.c₀ := P.bounds.choose_spec.choose_spec.1
theorem hcf : 0 < P.cf := zero_lt_one.trans_le P.bounds.choose_spec.choose_spec.2.1
theorem jet : Box P.c₀ P.cf T P.f := P.bounds.choose_spec.choose_spec.2.2.1
theorem derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖P.phaseD t z‖ ≤ P.cf :=
  P.bounds.choose_spec.choose_spec.2.2.2

def shift (s : ℝ) (r : ℝ) := P.f (s+r)
theorem shifted (hs : 0 ≤ s) (hd : s+d ≤ T) (hr : P.c₀ ≤ R) (hl : P.cf ≤ L) :
    Mild (P.f s) R L d (shift P s) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans hd⟩
  have B : Box R L d (shift P s) := by
    refine ⟨⟨P.hcf.le.trans hl,?_,fun t ht z => (P.jet.bd _ (sub t ht) z).trans hl,
      fun t ht z hz => (P.jet.supp _ (sub t ht) z hz).trans hr⟩,?_⟩
    · exact P.fc.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
        (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)
    · intro t ht z w
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (P.phaseDeriv _ (sub t ht) y).hasFDerivWithinAt)
        (fun y _ => (P.derivBound _ (sub t ht) y).trans hl) convex_univ (mem_univ w) (mem_univ z)
  refine ⟨B,?_⟩
  intro t ht z
  unfold update
  rw [B.back_eq ht]
  let u := (B.flow ht).atPhase z
  have he : u t = z := (B.flow ht).initial ht _
  rcases ht.1.eq_or_lt with h0|h0
  · change P.f (s+t) z = P.f s (u 0)
    rw [h0,he,← h0,add_zero]
  let g := fun r => P.f (s+r) (u r)
  have hu : ContinuousOn u (Icc 0 t) := ((B.flow ht).continuousOn z).mono (Icc_subset_Icc_right ht.2)
  have hc : ContinuousOn g (Icc 0 t) := P.fc.comp
    ((continuousOn_const.add continuousOn_id).prodMk hu)
    (fun _ h => ⟨sub _ (Icc_subset_Icc_right ht.2 h),trivial⟩)
  have hv (r : ℝ) (h : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have ha : s+r ∈ Ioo 0 T := ⟨by linarith [h.1],by linarith [h.2,ht.2]⟩
    have hh := ((hasDerivAt_id' r).const_add s).prodMk
      (path_deriv B ht z (show r ∈ Ioo 0 d from ⟨h.1,h.2.trans_le ht.2⟩))
    rw [← P.vlasov _ ha (u r)]
    exact (P.derivative _ ha _).comp_hasDerivAt r hh
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hc hv
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr h0).ne')
  unfold g at hh
  rw [he,add_zero] at hh
  exact hh

end First

def first (P : ClassicalDensity T) : First T :=
  ⟨P.f,P.fc,P.df,P.derivative,P.vlasov,P.phaseD,P.phaseDeriv,P.phaseC,_,P.jet.supp⟩
end
end CoulombR3.Section2.Background.Picard.Tower
