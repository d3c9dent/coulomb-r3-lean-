import CoulombR12.Hessian.Small

/-! Continuity in L¹ of the phase profiles centered at a spatial observation point. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hessian
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T s t r δ : ℝ} {x y : R3} {g : ℝ → PhasePoint → G}
  {P : Density T}

abbrev Point := ℝ × R3
abbrev zone (T : ℝ) : Set Point := Icc 0 T ×ˢ univ

def profile (g : ℝ → PhasePoint → G) (p : Point) (z : PhasePoint) :=
  g p.1 (flipAt p.2 z)

def gap (g : ℝ → PhasePoint → G) (q p : Point) :=
  ∫ z, ‖profile g q z - profile g p z‖

variable {p q : Point}

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
lemma gap_nn (g : ℝ → PhasePoint → G) (p q : Point) : 0 ≤ gap g p q :=
  integral_nonneg fun _ => norm_nonneg _

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
lemma box (h : CompactJet R C T g) (hp : p ∈ zone T)
    (z : PhasePoint) (ne : profile g p z ≠ 0) : ‖z‖ ≤ R+‖p.2‖ := by
  have e := h.supp _ hp.1 _ ne
  change ‖((p.2-z.1,z.2) : PhasePoint)‖ ≤ R at e
  rw [Prod.norm_def,max_le_iff] at e ⊢
  exact ⟨by linarith [norm_sub_norm_le z.1 p.2,norm_sub_rev z.1 p.2,e.1],
    by linarith [e.2,norm_nonneg p.2]⟩

lemma profile_cont (h : CompactJet R C T g) (hp : p ∈ zone T) :
    Continuous (profile g p) :=
  (h.slice hp.1).comp (show Continuous (fun z : PhasePoint => (p.2-z.1,z.2)) by fun_prop)

lemma profile_int (h : CompactJet R C T g) (hp : p ∈ zone T) :
    Integrable (profile g p) :=
  (profile_cont h hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+‖p.2‖))
      (fun z hz => mem_closedBall_zero_iff.mpr (box h hp z hz)))

lemma gap_small (h : CompactJet R C T g) (hp : p ∈ zone T) :
    Tendsto (fun q => gap g q p) (𝓝[zone T] p) (𝓝 0) := by
  have m (z : PhasePoint) : ContinuousWithinAt (fun q => profile g q z) (zone T) p := by
    have hh : Continuous (fun q : Point => (q.1,flipAt q.2 z)) := by
      change Continuous (fun q : Point => (q.1,q.2-z.1,z.2))
      fun_prop
    exact (h.cont.comp (hh.continuousOn (s:=zone T)) (fun q hq => ⟨hq.1,mem_univ _⟩)) p hp
  let A := closedBall (0:PhasePoint) (R+‖p.2‖+1)
  have b : Integrable (A.indicator (fun _ => 2*C)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have a : ContinuousWithinAt (fun q => gap g q p) (zone T) p := by
    refine continuousWithinAt_of_dominated
      (F:=fun q z => ‖profile g q z-profile g p z‖) ?_ ?_ b
      (Eventually.of_forall fun z => ((m z).sub continuousWithinAt_const).norm)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((profile_int h hq).sub (profile_int h hp)).norm.1
    filter_upwards [self_mem_nhdsWithin,continuous_snd.continuousWithinAt.preimage_mem_nhdsWithin
      (ball_mem_nhds p.2 one_pos)] with q hq hqp
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,two_mul]
      exact (norm_sub_le ..).trans (add_le_add (h.bd _ hq.1 _) (h.bd _ hp.1 _))
    rw [indicator_of_notMem hz]
    have l : R+‖p.2‖+1 < ‖z‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)
    have zp : profile g p z = 0 := by_contradiction fun ne => by linarith [box h hp z ne]
    have zq : profile g q z = 0 := by
      by_contra ne
      have bq := mem_ball.mp (show q.2 ∈ ball p.2 1 from hqp)
      rw [dist_eq_norm] at bq
      linarith [norm_sub_norm_le q.2 p.2,box h hq z ne]
    rw [zp,zq,sub_zero,norm_zero]
  have e : gap g p p = 0 := by simp [gap]
  exact e ▸ (show Tendsto (fun q => gap g q p) (𝓝[zone T] p) (𝓝 (gap g p p)) from a)

end
end CoulombR12.Hessian
