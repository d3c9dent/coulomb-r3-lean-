import CoulombR12.ComparisonDetails.Grid

/-! A measurable mesh cover, with radius 3 C η and an explicit quadratic volume bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ComparisonDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {N K L C D r R t b a η ρ T δ : ℝ}
set_option synthInstance.maxSize 8192

lemma volume_ball (x : R3) (rp : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r^3*unitBallVolumeR3) := by
  rw [←ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  exact congrArg ENNReal.ofReal (volume_real_closedBall_R3 x rp)

def factor (C : ℝ) := (3*C)^3 * C^3 * unitBallVolumeR3^2

theorem grid (F : Branch.End T C) (tn : 0 ≤ T) (cn : 0 ≤ C) (hp : 0 < η) (hu : η ≤ 1) :
    ∃ E : Set PhasePoint, MeasurableSet E ∧ F.ok (C*η) ⊆ E ∧
      volume E ≤ ENNReal.ofReal ((T+1)*factor C*η^2) := by
  let n := ⌊T/η⌋₊+1
  let time (j : Fin n) := (j:ℝ) * η
  let box (j : Fin n) : Set PhasePoint :=
    closedBall (F.Z (time j)) (3*C*η) ×ˢ closedBall 0 C
  let G (j : Fin n) := F.Φ (time j) ⁻¹' box j
  have h (j : Fin n) : time j ∈ Icc 0 T := by
    have l : j.val ≤ ⌊T/η⌋₊ := Nat.le_of_lt_succ j.isLt
    refine ⟨by unfold time;positivity,(le_div_iff₀ hp).mp ?_⟩
    exact (Nat.cast_le.mpr l).trans (Nat.floor_le (div_nonneg tn hp.le))
  have bm (j) : MeasurableSet (box j) := measurableSet_closedBall.prod measurableSet_closedBall
  refine ⟨⋃ j, G j,MeasurableSet.iUnion (fun j => (F.preserves _ (h j)).measurable (bm j)),?_,?_⟩
  · rintro z ⟨u,v,t,ht,i⟩
    obtain ⟨m,hm,_,_,l,r⟩ := mesh cn hp v F.target ht i
    exact mem_iUnion.mpr ⟨m,mem_closedBall_iff_norm.mpr (l.trans r),
      mem_closedBall_zero_iff.mpr (u _ hm)⟩
  have eq (m) : volume (G m) = ENNReal.ofReal (factor C*η^3) := by
    change volume (F.Φ (time m) ⁻¹' box m) = _
    rw [(F.preserves _ (h m)).measure_preimage (bm m).nullMeasurableSet]
    unfold box
    rw [Measure.volume_eq_prod,Measure.prod_prod,volume_ball _ (by positivity),volume_ball _ cn,
      ← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
    congr 1
    unfold factor
    ring
  have fn : 0 ≤ factor C := by unfold factor;positivity
  refine (measure_iUnion_fintype_le volume G).trans ?_
  simp_rw [eq]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (mesh_sum tn hp hu fn)

end
end CoulombR12.ComparisonDetails
