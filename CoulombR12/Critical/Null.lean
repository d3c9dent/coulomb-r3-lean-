import CoulombR12.Critical.Onset
import CoulombR12.Endpoint.Nonzero

/-! Null fields and the launch-time criterion for rank two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Critical
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Directional
variable {U : ℝ} {Q : Density U} {u : ℝ → R3}
attribute [local irreducible] Density.J m

open Exceptional (blockB)
open RankTest (matrix)
open Shooting (rank)

/-- A full-length null field attains the lower envelope in its launch
direction at time zero. Dividing B by the elapsed time before taking
the limit recovers the direction, not the zero vector. -/
theorem initial (sp : 0 < S) (i : S ≤ T) (q : Nonnegative P S)
    (k : blockB P 0 S z v = 0) :
    m P 0 v = form (P.J 0 z.1) v := by
  let w (t : ℝ) := matrix P 0 t z v
  have a : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,sp.le.trans i⟩
  have c : Continuous w :=
    (RankTest.matrix_cont P a.2 continuous_const continuous_id continuous_const).clm_apply
      continuous_const
  have u : ContinuousOn (fun t => m P t (w t)) (Icc 0 T) :=
    along P continuousOn_id c.continuousOn (fun _ h => h)
  have j : ContinuousOn (fun t => P.J t (P.move 0 t z).1) (Icc 0 T) :=
    P.cj.comp (continuousOn_id.prodMk (P.curve_cont 0 z).fst.continuousOn)
      (fun _ h => ⟨h,trivial⟩)
  have g : ContinuousOn (fun t => form (P.J t (P.move 0 t z).1) (w t)) (Icc 0 T) :=
    c.continuousOn.inner (j.clm_apply c.continuousOn)
  have l : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (sp.trans_le i)) Ioo_subset_Icc_self)
  have e : (fun t => m P t (w t)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => form (P.J t (P.move 0 t z).1) (w t)) := by
    filter_upwards [Ioo_mem_nhdsGT sp] with t ht
    have b : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le.trans i⟩
    have f := Variation.jacobi_flight P le_rfl sp i z v
    unfold w
    rw [RankTest.matrix_eq P a b ht.1.ne',show ((t-0)⁻¹ • blockB P 0 t z) v =
      (t-0)⁻¹ • blockB P 0 t z v from rfl,
      homogeneity P b,form_smul]
    exact congrArg (_ * ·) (f.attains le_rfl i q k (Ioo_subset_Icc_self ht))
  have h := tendsto_nhds_unique (((u 0 a).tendsto.mono_left l).congr' e)
    ((g 0 a).tendsto.mono_left l)
  simpa only [w,RankTest.matrix_self P a,ContinuousLinearMap.id_apply,P.move_self a] using h

/-- A sufficient strict inequality on the plane perpendicular to each
spatial launch point, needed only at the initial time. -/
def Gap (P : Density T) :=
  ∀ x v : R3, v ≠ 0 → ⟪x,v⟫ = 0 → m P 0 v < form (P.J 0 x) v

end
end CoulombR12.Critical
