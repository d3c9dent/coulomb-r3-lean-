import CoulombR12.Passages.Peaks

/-! Left limits of both peaks. The two dates in a maximizing pair
are clipped at v−ℓ and v respectively, preserving the lag. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Trace
variable {N Q s v u ℓ a b t : ℝ} {f : ℝ → ℝ} (F : Trace N Q f s)
include F

theorem crop (h : v ∈ Icc 0 s) : Trace N Q f v :=
  ⟨F.count,F.speed,h.1,F.cont.mono (Icc_subset_Icc_right h.2),
    fun _ ht => F.pos _ (Icc_subset_Icc_right h.2 ht)⟩

theorem primary_mono (h : v ∈ Icc 0 s) : peak N Q f v ≤ peak N Q f s :=
  F.maximum (Icc_subset_Icc_right h.2 (F.crop h).first_mem)

theorem secondary_mono (h : v ∈ Icc 0 s) (ℓ : ℝ) :
    second N Q f v ℓ ≤ second N Q f s ℓ := by
  by_cases e : 0 < second N Q f v ℓ
  · obtain ⟨a,x,b,y,d,m⟩ := (F.crop h).attained e
    exact m.symm.le.trans (F.pair (Icc_subset_Icc_right h.2 x) (Icc_subset_Icc_right h.2 y) d)
  exact (le_of_not_gt e).trans (F.nonneg ℓ)

theorem zero_of_early (lt : s < ℓ) : second N Q f s ℓ = 0 := by
  apply le_antisymm _ (F.nonneg ℓ)
  by_contra! x
  obtain ⟨a,h,b,k,d,_⟩ := F.attained x
  have j : |a-b| ≤ s := by rw [abs_le]; constructor <;> linarith [h.1,h.2,k.1,k.2]
  linarith

theorem at_clip (h : t ∈ Icc 0 s) (d : a < s) (l : t ≤ s-a) :
    Tendsto (fun v => height N Q f (min t (v-a))) (𝓝[<] s) (𝓝 (height N Q f t)) := by
  have y : Tendsto (fun v => min t (v-a)) (𝓝[<] s) (𝓝 (min t (s-a))) :=
    ((continuous_const.min (continuous_id'.sub continuous_const)).tendsto s).mono_left
      nhdsWithin_le_nhds
  rw [min_eq_left l] at y
  refine (F.cont_height t h).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨y,?_⟩)
  filter_upwards [Ioo_mem_nhdsLT d] with v hv
  exact ⟨le_min h.1 (sub_nonneg.mpr hv.1.le),(min_le_left ..).trans h.2⟩

theorem primary_left (p : 0 < s) :
    Tendsto (fun v => peak N Q f v) (𝓝[<] s) (𝓝 (peak N Q f s)) := by
  have h := F.at_clip F.first_mem p (by simpa using F.first_mem.2)
  simp only [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT p] with v hv
    exact (F.crop ⟨hv.1.le,hv.2.le⟩).maximum
      ⟨le_min F.first_mem.1 hv.1.le,min_le_right ..⟩
  · filter_upwards [Ioo_mem_nhdsLT p] with v hv
    exact F.primary_mono ⟨hv.1.le,hv.2.le⟩

theorem ordered_pair (e : 0 < second N Q f s ℓ) :
    ∃ a ∈ Icc 0 s, ∃ b ∈ Icc 0 s, ℓ ≤ b-a ∧
      min (height N Q f a) (height N Q f b) = second N Q f s ℓ := by
  obtain ⟨a,h,b,k,d,m⟩ := F.attained e
  rcases le_total a b with l|l
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)] at d
    exact ⟨a,h,b,k,d,m⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at d
    exact ⟨b,k,a,h,d,(min_comm ..).trans m⟩

end Passages.Trace
end
end CoulombR12
