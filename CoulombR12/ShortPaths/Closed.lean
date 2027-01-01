import CoulombR12.ShortPaths.Short

/-! Borel measurability for closed four-b witnesses, using rational enlargements and compact attainment, with no time mesh or probability loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct

theorem edge_family (hs : s ≤ B.T) (x : Track s b R X) (y : Track s b R Y) (i : Fin (k+2)) :
    Family s (fun z : PathProduct.Sample k => edge B X Y z i) := by
  unfold edge fanWordPhase
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact ⟨y.meas.comp measurable_snd,fun _ => y.cont⟩
  | cast j =>
    simp only [Fin.snoc_castSucc]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ⟨x.meas.comp measurable_snd,fun _ => x.cont⟩
    | succ j =>
      simp only [Fin.cons_succ]
      exact ⟨B.hΦ_joint.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)),
        fun _ => free_cont hs _⟩

theorem closed_hit {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ → PhasePoint}
    (a : Family s f) (d : Family s g) (hs : 0 ≤ s) :
    MeasurableSet {z | ∃ t ∈ Icc 0 s, fanHitScore b (f z t) (g z t) ≤ 4*b} := by
  let w (z : Ω) t := fanHitScore b (f z t) (g z t)
  have m (t : ℝ) : Measurable fun z => w z t := by
    have x := a.slice t
    have y := d.slice t
    unfold w fanHitScore
    fun_prop
  have c (z : Ω) : ContinuousOn (w z) (Icc 0 s) := by
    have x := a.cont z
    have y := d.cont z
    unfold w fanHitScore
    fun_prop
  have eq : {z | ∃ t ∈ Icc 0 s, fanHitScore b (f z t) (g z t) ≤ 4*b} =
      ⋂ q : {q : ℚ // 4*b < (q:ℝ)}, {z | ∃ t ∈ Icc 0 s, w z t < q.val} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · rintro ⟨t,ht,p⟩ q
      exact ⟨t,ht,p.trans_lt q.property⟩
    intro h
    obtain ⟨t,ht,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) (c z)
    refine ⟨t,ht,?_⟩
    change w z t ≤ 4*b
    by_contra! l
    obtain ⟨q,u,v⟩ := exists_rat_btwn l
    obtain ⟨r,hr,a⟩ := h ⟨q,u⟩
    exact (lo hr).not_gt (a.trans v)
  rw [eq]
  exact MeasurableSet.iInter fun q => measurableSet_exists_strict_prefix_hit hs m c

theorem measurable (hs : s ∈ Icc 0 B.T) (x : Track s b R X) (y : Track s b R Y) :
    MeasurableSet (allHits B s b X Y k) := by
  unfold allHits
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    closed_hit (edge_family hs.2 x y i.castSucc) (edge_family hs.2 x y i.succ) hs.1

end
end CoulombR12.ShortPaths
