import CoulombR12.LaunchRules.Width
import CoulombR12.Fan.Targets

/-! The preselected target class contains the clamped ordinary curve at every positive tolerance. Agreement on the physical interval is enough. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)

open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open Returns (Weights Threshold growth growth_pos)
open Exceptional (domainSize domain_pos)
open Comparison (region bound monitor)
open FreeLaunch (Rules half Target FollowsPrefix)
variable {W₀ : Weights} {c : ℝ} {m : ℕ} {S : Threshold W₀ (Initial.law F.extended)}

open Exceptional (good curves Curve part spanI residual good_mono)
open Exceptional.Application (clip_dist)
open LaunchTest (ordinary)

set_option maxHeartbeats 220000 in
lemma agree {Y : Curve} (dn : 0 ≤ D) (h : Y ∈ good F.toDensity D p m)
    (e : EqOn (ordinary F.toDensity z) Y (Icc 0 T)) :
    ordinary F.toDensity z ∈ good F.toDensity D p m := by
  obtain ⟨hy,l,le,f,j⟩ := h
  have g (t : ℝ) : ordinary F.toDensity z t = Y (Density.clip F.origin.2 t) :=
    (Initial.at_clip F.toDensity t z F.origin.2).trans (e (Density.clip F.origin.2 t).property)
  have v : ordinary F.toDensity z ∈ curves D := by
    refine ⟨fun t => (congrArg norm (g t)).le.trans (hy.1 _),?_⟩
    intro s t
    rw [g s,g t]
    refine (hy.2 _ _).trans ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (clip_dist F.origin.2 s t) dn
  refine ⟨v,l,le,f,j.time,j.dates,?_⟩
  intro i
  have y := j.approx i
  have k : spanI (f i) ⊆ Icc 0 T := Icc_subset_Icc (j.dates i).1 (j.dates i).2.2
  refine ⟨⟨y.bounds.1,v⟩,?_,?_⟩
  · intro t ht
    simp only [part,e (k ht)]
    exact y.near _ ht
  intro s hs t ht
  simp only [Exceptional.residual,part,e (k hs),e (k ht)]
  exact y.error _ hs _ ht

lemma for_target (b : Fan.TargetClass F L D m) (hz : ‖z‖ ≤ L) (pn : 0 < p) :
    ordinary F.toDensity z ∈ good F.toDensity D p m := by
  have l : Tendsto LaunchTest.fine atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.499)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds pn)).exists
  obtain ⟨Y,hy,f⟩ := b.free k T le_rfl z (mem_closedBall_zero_iff.mpr hz)
  refine agree (F:=F) b.dn (good_mono _ b.dn (by unfold LaunchTest.fine;positivity) hk.le m hy) ?_
  intro t ht
  exact (congrArg Prod.fst (Fan.eval_free F ht z)).symm.trans (f t ht)

end
end CoulombR12.LaunchRules
