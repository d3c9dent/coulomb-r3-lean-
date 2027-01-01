import CoulombR12.Exceptional.ClosedParts

/-! Clamped position of a bounded trajectory. Transfer from intervals
avoiding a small bad set to the single compact family good. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move


structure Track (Y : ℝ → PhasePoint) (T L : ℝ) : Prop where
  cont : ContinuousOn Y (Icc 0 T)
  bound : ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ L
  pos : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, (Y t).1 - (Y s).1 = ∫ r in s..t, (Y r).2

lemma clip_dist (h : 0 ≤ T) (s t : ℝ) :
    |(Density.clip h s : ℝ) - (Density.clip h t : ℝ)| ≤ |s-t| := by
  change |max 0 (min T s) - max 0 (min T t)| ≤ _
  rw [max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have b := abs_min_sub_min_le_max T s T t
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (s-t))] using b

lemma Track.lip (h : Track Y T L) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (Y t).1 (Y s).1 ≤ L*|t-s| := by
  rw [dist_eq_norm,h.pos s hs t ht]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    (norm_snd_le (Y r)).trans (h.bound r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)))

def Track.trace (h : Track Y T L) (tn : 0 ≤ T) : Curve where
  toFun t := (Y (Density.clip tn t)).1
  continuous_toFun :=
    h.cont.fst.comp_continuous ((continuous_subtypeVal.comp (Density.clip_cont tn)))
      (fun t => (Density.clip tn t).property)

theorem Track.trace_eq (h : Track Y T L) (tn : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    h.trace tn t = (Y t).1 := by
  change (Y (Density.clip tn t)).1 = _
  rw [Density.clip_eq tn ht]

theorem Track.curve (h : Track Y T L) (tn : 0 ≤ T) (d : L ≤ D) :
    h.trace tn ∈ curves D := by
  refine ⟨fun t => (norm_fst_le (Y (Density.clip tn t))).trans
    ((h.bound _ (Density.clip tn t).property).trans d),?_⟩
  have ln := (norm_nonneg _).trans (h.bound 0 (left_mem_Icc.mpr tn))
  intro s t
  rw [Real.dist_eq]
  exact (h.lip (Density.clip tn t).property (Density.clip tn s).property).trans
    (mul_le_mul d (clip_dist tn s t) (abs_nonneg _) (ln.trans d))

theorem Track.good_of_cut (h : Track Y T L) (tn : 0 ≤ T)
    (dn : L ≤ D) (d : domainSize P L ≤ D)
    (rp : 0 < r) (w : CoveredByIntervals I n r)
    (ha : 0 ≤ A) (room : A*growth P ≤ D*p^(0.45:ℝ))
    (len : n*(3*r) ≤ D*p^(0.45:ℝ))
    (f : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → Disjoint (Icc a b) I →
      Defect P Y (Icc a b) A) :
    h.trace tn ∈ good P D p (2^n) := by
  obtain ⟨m,c,u,v,y,z,g⟩ := cut T 0 T I rp w
  refine join P (h.curve tn dn) ha d room (ι:=Fin m) (by simpa using c) u v y ?_ ?_
  · have e (s : Set ℝ) (ms : MeasurableSet s) :
        (times T).real sᶜ = (times T).real (Icc 0 T \ s) := by
      rw [times,measureReal_restrict_apply ms.compl,
        measureReal_restrict_apply (measurableSet_Icc.diff ms),inter_eq_self_of_subset_left sdiff_subset,
        inter_comm]
      rfl
    rw [e _ (MeasurableSet.iUnion fun i => measurableSet_Icc)]
    exact g.trans len
  · intro i
    obtain ⟨a,b,c⟩ := y i
    exact ⟨Y,f _ _ a b c (z i),fun _ ht => h.trace_eq tn (Icc_subset_Icc a c ht),
      h.bound _ ⟨a,b.trans c⟩⟩

end Application

end Exceptional
end
end CoulombR12
