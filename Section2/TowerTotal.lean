import CoulombR3.Section2.TowerMixed
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Asymptotics
variable {T : ℝ} {f d : ℝ → X → Y} [FiniteDimensional ℝ Y]
def totalMap (v : Y) (A : X →L[ℝ] Y) : (ℝ × X) →L[ℝ] Y :=
  (fst ℝ ℝ X).smulRight v + A.comp (snd ℝ ℝ X)

theorem total (hf : S 1 T f) (hd : S 0 T d) (e : DT T f d)
    (p : ℝ × X) (hp : p ∈ Icc 0 T ×ˢ (univ : Set X)) :
    HasFDerivWithinAt (uncurry f) (totalMap (d p.1 p.2) (fderiv ℝ (f p.1) p.2))
      (Icc 0 T ×ˢ univ) p := by
  have hc := hf.cont
  have hdc := hd.cont
  rw [S] at hf
  have hx := ((hf.2.1 _ hp.1 p.2).hasFDerivAt.comp p
    (snd ℝ ℝ X).hasFDerivAt).hasFDerivWithinAt (s := Icc 0 T ×ˢ univ)
  have ht : (fun q : ℝ × X => f q.1 q.2 - f p.1 q.2 - (q.1-p.1) • d p.1 p.2)
      =o[𝓝[Icc 0 T ×ˢ univ] p] (fun q => q-p) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ,hd',hδ⟩ := Metric.continuousWithinAt_iff.mp (hdc p hp) ε hε
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hd')] with q hq hqp
    have sub := uIcc_subset_Icc hp.1 hq.1
    have ii (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
        IntervalIntegrable (fun r => d r q.2) volume a b :=
      ContinuousOn.intervalIntegrable ((slice hdc q.2).mono (uIcc_subset_Icc ha hb))
    have ho : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hp.1.1.trans hp.1.2⟩
    have eq : f q.1 q.2 - f p.1 q.2 = ∫ r in p.1..q.1, d r q.2 := by
      rw [primitive_time hc hdc e hq.1 q.2, primitive_time hc hdc e hp.1 q.2,
        ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ ho hp.1) (ii _ _ hp.1 hq.1)]
      abel
    rw [eq,← intervalIntegral.integral_const,← intervalIntegral.integral_sub
      (ii _ _ hp.1 hq.1) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans ?_
    · intro r hr
      have hr' := uIoc_subset_uIcc hr
      have hq' := mem_ball.mp hqp
      rw [Prod.dist_eq,max_lt_iff] at hq'
      have hw : dist (r,q.2) p < δ := by
        rw [Prod.dist_eq,max_lt_iff]
        refine ⟨?_,hq'.2⟩
        simp only [Real.dist_eq,abs_lt] at hq' ⊢
        rcases mem_uIcc.mp hr' with h|h <;> constructor <;> linarith [h.1,h.2,hq'.1.1,hq'.1.2]
      exact (show ‖d r q.2 - d p.1 p.2‖ < ε by
        rw [← dist_eq_norm]; exact hδ ⟨sub hr',trivial⟩ hw).le
    · exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left ..) hε.le
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  refine (ht.add hx.isLittleO).congr_left ?_
  intro q
  simp only [uncurry,comp_apply,totalMap,add_apply,smulRight_apply,ContinuousLinearMap.comp_apply,
    show (fst ℝ ℝ X) (q-p) = q.1-p.1 from rfl]
  abel

theorem regular {u : ℝ → PhasePoint → Y} {R : ℝ} (hT : 0 < T)
    (b : CompactJet R C T u) (h : Q n T u) :
    ContDiffOn ℝ n (uncurry u) (Icc 0 T ×ˢ univ) := by
  induction n generalizing Y C with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (h.space 0).cont
  | succ n ih =>
    have j := h.space 1
    have k := h.lower
    have l := j
    rw [S] at l
    obtain ⟨B,H⟩ := derivative_box b (fun t ht x => (l.2.1 t ht x).hasFDerivAt) l.2.2.cont
    have h1 := ih H (k.dx hT b)
    obtain ⟨_,v,e,a⟩ := h
    obtain ⟨M,m⟩ := time_box hT b e (a.space 0).cont
    have h2 := ih m a
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
    refine ⟨by simp,_,?_,total j (a.space 0) e⟩
    change ContDiffOn ℝ _ (fun p => totalMap (uncurry v p)
      (uncurry (fun t => fderiv ℝ (u t)) p)) _
    unfold totalMap
    fun_prop

theorem smooth (P : ClassicalDensity T) (ht : 0 < T) (hp : Jet.Smooth (P.f 0)) :
    ContDiffOn ℝ ∞ (uncurry P.f) (Icc 0 T ×ˢ univ) :=
  contDiffOn_infty.mpr fun k => regular ht P.jet (mixed P ht hp k)
end
end CoulombR3.Section2.Background.Picard.Tower

