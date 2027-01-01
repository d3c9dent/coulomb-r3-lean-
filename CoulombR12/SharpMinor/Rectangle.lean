import CoulombR12.SharpMinor.Accuracy
import CoulombR12.SharpMinor.Mesh
import CoulombR12.Returns.Fibres

/-! Projection and fibre estimates for the two-coordinate minor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SharpMinor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist line_volume lineCost card_grid)
variable {T R M p : ℝ} {j y : R3}

/-- Taylor and target-error remainder on a planar slice. There is no
assumption of differentiability of the error between target and model. -/
def planar (p M : ℝ) (E : Set (ℝ × ℝ)) : Prop :=
  ∀ r s, (r,s) ∈ E → ∃ j y, goodPair p j y ∧ ‖j‖ ≤ M ∧ ‖y‖ ≤ M ∧
    ∀ a t, (a,t) ∈ E → ‖(t-s) • j + (a-r) • y‖ ≤ remainder M p |t-s| |a-r|

def fee (R T : ℝ) := lineCost R T * ((2*T+1)*2)

theorem rectangle (rn : 0 ≤ R) (tn : 0 ≤ T) (pp : 0 < p) (pu : p ≤ 1)
    (ac : Accurate p M) (ex : ExactLine p M)
    {E : Set (ℝ × ℝ)} (cl : IsCompact E)
    (box : ∀ r t, (r,t) ∈ E → |r| ≤ R ∧ |t| ≤ T)
    (e : planar p M E) : volume.real E ≤ fee R T * p^(1.1309:ℝ) := by
  let U := Prod.fst '' E
  have m : IsCompact U := cl.image continuous_fst
  have h : volume.real U ≤ lineCost R T * p^(0.1334:ℝ) := by
    refine (grid_volume (H:=fun r t => (r,t) ∈ E) rn tn pp pu ?_ ?_).2
    · rintro _ ⟨⟨r,t⟩,k,rfl⟩
      exact ⟨(box _ _ k).1,t,(box _ _ k).2,k⟩
    intro s t r a h g x y
    obtain ⟨_,_,b,j,c,z⟩ := e r s h
    exact b.narrow ac j c x y (z a t g)
  let c := (2*T+1)*2 * p^(0.9975:ℝ)
  have v (r : ℝ) : fibre volume E r ≤ U.indicator (fun _ => c) r := by
    rw [fibre]
    by_cases hr : r ∈ U
    · rw [indicator_of_mem hr]
      apply (small_fibre tn pp pu (U:=Prod.mk r ⁻¹' E)
        (fun t h => (box _ _ h).2) ?_).2
      intro s hs t ht l
      obtain ⟨j,y,g,_,_,z⟩ := e r s hs
      apply ex _ (abs_nonneg _) l
      have k := z r t ht
      rw [sub_self,zero_smul,add_zero,abs_zero,norm_smul,Real.norm_eq_abs] at k
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left g.1 (abs_nonneg _)).trans k
    have q : Prod.mk r ⁻¹' E = ∅ := eq_empty_of_forall_notMem
      fun t g => hr ⟨(r,t),g,rfl⟩
    rw [q,measureReal_empty,indicator_of_notMem hr]
  obtain ⟨i,l⟩ := fibre_fubini (μ:=volume) (ν:=volume) cl.measurableSet
    cl.measure_lt_top.ne
  have ic : Integrable (U.indicator (fun _ => c)) volume :=
    (integrable_indicator_iff m.measurableSet).mpr (integrableOn_const m.measure_lt_top.ne)
  refine l.le.trans ((integral_mono i ic v).trans ?_)
  rw [integral_indicator m.measurableSet,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h (by unfold c; positivity : 0 ≤ c)).trans_eq ?_
  unfold c fee
  rw [show (1.1309:ℝ) = 0.1334+0.9975 by norm_num,Real.rpow_add pp]
  ring

end
end CoulombR12.SharpMinor
