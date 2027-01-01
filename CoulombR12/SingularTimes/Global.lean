import CoulombR12.SingularTimes.Translated

/-! A finite time covering chosen before the leg and radius, yielding the full-interval length bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

theorem finite_cover (dp : 0 < δ) (kp : 0 < K) (a b : ℝ) :
    ∃ C, 0 < C ∧ ∀ B : ℝ → Mat, Estimates B a b δ K →
      ∀ r, 0 ≤ r → volume (Bad B (Icc a b) r) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨U,_,fin,cov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a:=a) (b:=b))
    (half_pos dp)
  let F := fin.toFinset
  let j (t : ℝ) := Icc a b ∩ ball t (δ/2)
  refine ⟨(F.card:ℝ)*6*K + 1,by positivity,?_⟩
  intro B h r rn
  have sub : Bad B (Icc a b) r ⊆ ⋃ t ∈ F, Bad B (j t) r := by
    intro x hx
    obtain ⟨t,m,d⟩ := mem_iUnion₂.mp (cov hx.1)
    exact mem_iUnion₂.mpr ⟨t,fin.mem_toFinset.mpr m,⟨hx.1,d⟩,hx.2⟩
  have short (t) : ∀ u ∈ j t, ∀ v ∈ j t, |u-v| ≤ δ := by
    intro u hu v hv
    rw [←Real.dist_eq]
    have ku := mem_ball.mp hu.2
    have kv := mem_ball.mp hv.2
    linarith only [ku,kv,dist_triangle_right u v t]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le F (fun t => Bad B (j t) r)).trans
    ((Finset.sum_le_sum (fun t _ => (h _ inter_subset_left (short t) r rn).2.2)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [rn])

theorem total {F : RoughSpatialField}
    (sym : ∀ r ∈ Icc a b, ∀ z x y, ⟪F.spatial r z x,y⟫ = ⟪x,F.spatial r z y⟫) :
    ∃ C, 0 < C ∧ ∀ (k : RoughActualCut F a b) (v : R3) (r : ℝ), 0 ≤ r →
      volume (Bad (response k v) (Icc a b) r) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨δ,K,dp,kp,h⟩ := translated sym
  obtain ⟨C,cp,e⟩ := finite_cover dp kp a b
  exact ⟨C,cp,fun k v => e _ (h k v)⟩

end
end CoulombR12.SingularTimes
