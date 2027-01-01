import CoulombR12.Marks.Left
import CoulombR12.Passages.Profile

/-! At the first possible lag a jump is allowed. Before that date
the secondary is zero, and after it the left limit is the actual value. -/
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

theorem secondary_left (p : 0 < ℓ) (d : ℓ < s) :
    Tendsto (fun v => second N Q f v ℓ) (𝓝[<] s) (𝓝 (second N Q f s ℓ)) := by
  have h : ∀ᶠ v in 𝓝[<] s, second N Q f v ℓ ≤ second N Q f s ℓ := by
    filter_upwards [Ioo_mem_nhdsLT d] with v hv
    exact F.secondary_mono ⟨(p.trans hv.1).le,hv.2.le⟩ ℓ
  by_cases e : 0 < second N Q f s ℓ
  · obtain ⟨a,x,b,y,g,m⟩ := F.ordered_pair e
    have l := F.at_clip x d (by linarith [y.2])
    have r := F.at_clip y (p.trans d) (by simpa using y.2)
    have t := l.min r
    simp only [sub_zero,m] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ h
    filter_upwards [Ioo_mem_nhdsLT d] with v hv
    have q := p.trans hv.1
    have i : min a (v-ℓ) ∈ Icc 0 v :=
      ⟨le_min x.1 (sub_nonneg.mpr hv.1.le),(min_le_right ..).trans (sub_le_self _ p.le)⟩
    have j : min b v ∈ Icc 0 v := ⟨le_min y.1 q.le,min_le_right ..⟩
    refine (F.crop ⟨q.le,hv.2.le⟩).pair i j ?_
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le,le_min_iff]
    constructor <;> linarith [min_le_left a (v-ℓ),min_le_right a (v-ℓ)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_const_nhds ?_ h
    filter_upwards [Ioo_mem_nhdsLT d] with v hv
    exact (le_of_not_gt e).trans ((F.crop ⟨(p.trans hv.1).le,hv.2.le⟩).nonneg ℓ)

theorem birth (p : 0 < s) :
    second N Q f s s = min (height N Q f 0) (height N Q f s) := by
  have x := F.pair (left_mem_Icc.mpr F.time) (right_mem_Icc.mpr F.time)
    (ℓ:=s) (by rw [zero_sub,abs_neg,abs_of_pos p])
  have y := lt_min (F.hpos (left_mem_Icc.mpr F.time)) (F.hpos (right_mem_Icc.mpr F.time))
  obtain ⟨a,l,b,u,d,r⟩ := F.ordered_pair (y.trans_le x)
  have a₀ : a = 0 := by linarith [l.1,u.2]
  have b₀ : b = s := by linarith [l.1,u.2]
  rw [a₀,b₀] at r
  exact r.symm

end Passages.Trace
end
end CoulombR12
