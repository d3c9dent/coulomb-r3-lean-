import CoulombR12.CycleLocal.Positions

/-! Integrate the second launch phase after fixing the first in its admissible set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLocal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}

def radial (p : ℝ) := ENNReal.ofReal ((4*p)^3 * unitBallVolumeR3)
def localFactor (d : ℝ) := ENNReal.ofReal (((14/15:ℝ)*d)⁻¹ ^ 3)

def region (U : Motion) (K : Set PhasePoint) (p r s t : ℝ) :=
  {z : PhasePoint × PhasePoint | z.1 ∈ K ∧
    dist (U s z.1).1 (U s z.2).1 ≤ 4*p ∧ dist (U t z.1).1 (U t z.2).1 ≤ 4*r}

lemma region_m {U : Motion} (m : MeasurableSet K) (h : Measurable (uncurry U)) :
    MeasurableSet (region U K p r s t) := by
  have a (w : ℝ) : Measurable (U w) := h.comp (measurable_const.prodMk measurable_id)
  exact (m.preimage measurable_fst).inter ((measurableSet_le
    (((a s).comp measurable_fst).fst.dist ((a s).comp measurable_snd).fst)
    measurable_const).inter (measurableSet_le
    (((a t).comp measurable_fst).fst.dist ((a t).comp measurable_snd).fst) measurable_const))

lemma region_vol (F : FlowData a T) (H : Force T) (m : MeasurableSet K)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) (dp : 0 < d)
    (lo : d ≤ |t-s|) (hi : |t-s| ≤ Local.localTime F.toDensity.M) (pp : 0 < p) (rp : 0 < r) :
    volume (region (orbit F.toDensity H) K p r s t) ≤
      (localFactor d * (radial p * radial r)) * volume K := by
  let U := orbit F.toDensity H
  have e := region_m (p:=p) (r:=r) (s:=s) (t:=t) m (orbit_m F.toDensity H)
  rw [Measure.volume_eq_prod,Measure.prod_apply e,← lintegral_indicator_const m]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases h : x ∈ K
  · rw [indicator_of_mem h]
    let A := closedBall (U s x).1 (4*p)
    let B := closedBall (U t x).1 (4*r)
    have a : Prod.mk x ⁻¹' region U K p r s t ⊆ atTwo U s t ⁻¹' (A ×ˢ B) := by
      intro y hy
      exact ⟨(dist_comm ..).trans_le hy.2.1,(dist_comm ..).trans_le hy.2.2⟩
    refine (measure_mono a).trans ((positions F H hs ht dp lo hi
      measurableSet_closedBall measurableSet_closedBall).trans_eq ?_)
    rw [ball_eq _ (by positivity),ball_eq _ (by positivity)]
    rfl
  rw [indicator_of_notMem h,
    show Prod.mk x ⁻¹' region (orbit F.toDensity H) K p r s t = ∅ from
      Set.eq_empty_of_forall_notMem fun _ b => h b.1, measure_empty]

end
end CoulombR12.CycleLocal
