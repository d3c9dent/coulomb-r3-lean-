import CoulombR12.Classical.WindowField
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Window
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard Metric InitialWindow
open CoulombR12.C11 (Datum)

open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Datum} {P : Density T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


open Picard.Box
lemma phase_lip (P : Density T) (ht : t ∈ Icc 0 T)
    (h : P.D₀ t ≤ H) (z w : PhasePoint) :
    ‖lift (vector P.f t z - vector P.f t w)‖ ≤ (1+H)*‖lift (z-w)‖ := by
  have p := (gradient_nn P ht).trans h
  have a : ‖selfField P.f t z.1-selfField P.f t w.1‖ ≤ H*‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (P.de t ht x).hasFDerivWithinAt) (fun x _ => (P.bd t ht x).trans h)
      convex_univ (mem_univ _) (mem_univ _)
  have b := a.trans (mul_le_mul_of_nonneg_left (fst_le (z-w)) p)
  let e := vector P.f t z - vector P.f t w
  calc ‖lift e‖
    _ ≤ ‖e.1‖ + ‖e.2‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [euclidean]
      nlinarith [mul_nonneg (norm_nonneg e.1) (norm_nonneg e.2)]
    _ ≤ ‖lift (z-w)‖ + H*‖lift (z-w)‖ := add_le_add (snd_le (z-w)) b
    _ = _ := by ring

lemma step_int (P : Density T) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z : PhasePoint) : IntervalIntegrable (fun r =>
      vector P.f r ((trajectories P ht).atPhase z r)) volume t s :=
  (((mild P).toBox.vi _ ((trajectories P ht).continuousOn z)).mono_set
    (uIcc_subset_Icc ht hs)).intervalIntegrable

lemma speed_step (P : Density T) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z : PhasePoint) (b : ∀ r ∈ uIcc t s, ∀ x, ‖selfField P.f r x‖ ≤ M) :
    ‖z.2‖ ≤ ‖((trajectories P ht).atPhase z s).2‖ + M*|s-t| := by
  let U := trajectories P ht
  have a := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (U.equation z s hs)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ (step_int P ht hs z)] at a
  have j : ‖((U.atPhase z s).2 - z.2)‖ ≤ M*|s-t| := by
    rw [show (U.atPhase z s).2 - z.2 = _ from sub_eq_iff_eq_add'.mpr a]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => b r (uIoc_subset_uIcc hr) _)
  rw [norm_sub_rev] at j
  exact (norm_le_norm_sub_add z.2 (U.atPhase z s).2).trans
    ((add_le_add_left j _).trans_eq (add_comm ..))

open Picard.Box
local instance : ContinuousSMul ℝ E6 := csm E6

lemma pullback_growth (P : Density T) (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 t, P.D₀ s ≤ H) (z w : PhasePoint) :
    ‖lift ((trajectories P ht).atPhase z 0 - (trajectories P ht).atPhase w 0)‖ ≤
      ‖lift (z-w)‖ * Real.exp ((1+H)*t) := by
  let U := trajectories P ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let b (r : ℝ) := ‖lift (U.atPhase z r - U.atPhase w r)‖
  have cb : ContinuousOn b (Icc 0 t) :=
    (lift.continuous.comp_continuousOn
      (((U.continuousOn z).sub (U.continuousOn w)).mono sub)).norm
  have hh := reverse_bound ht.1 (norm_nonneg (lift (z-w)))
    (w:=fun _ => 1+H) intervalIntegrable_const
    (fun r hr => add_nonneg zero_le_one ((gradient_nn P (sub hr)).trans (h r hr))) cb ?_
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at hh
    exact hh
  intro s hs
  have ix := step_int P ht (sub hs) z
  have iy := step_int P ht (sub hs) w
  have i := ix.sub iy
  unfold b
  rw [U.equation z s (sub hs),U.equation w s (sub hs),add_sub_add_comm,
    ← intervalIntegral.integral_sub ix iy,map_add,← lift.intervalIntegral_comp_comm i]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [uIoc_of_ge hs.2,intervalIntegral.integral_of_le hs.2]
  have j := lift.integrable_comp i.def'
  rw [uIoc_of_ge hs.2] at j
  have u : Ioc s t ⊆ Icc 0 t := fun _ hr => ⟨hs.1.trans hr.1.le,hr.2⟩
  refine setIntegral_mono_on j.norm ((cb.integrableOn_Icc.mono_set u).const_mul (1+H))
    measurableSet_Ioc ?_
  intro r hr
  exact phase_lip P (sub (u hr)) (h r (u hr)) _ _

lemma slope_growth (P : Density T) (ht : t ∈ Icc 0 T)
    (hi : P.f 0 = I.p) (h : ∀ s ∈ Icc 0 t, P.D₀ s ≤ H) :
    Slope (P.f t) (grad I * Real.exp ((1+H)*t)) := by
  intro z w
  rw [from_initial P ht hi,from_initial P ht hi]
  exact (initial_slope I _ _).trans ((mul_le_mul_of_nonneg_left
    (pullback_growth P ht h z w) (grad_pos I).le).trans_eq (by ring))

lemma trial_zero (P : Density T) (ht : 0 ≤ T) (hi : P.f 0 = I.p) :
    Trial I P 0 := by
  constructor
  · intro z hz
    rw [hi] at hz
    exact (speed_bound hz).trans (le_add_of_nonneg_right zero_le_one)
  · intro z
    rw [← (P.phaseDeriv 0 ⟨le_rfl,ht⟩ z).fderiv,hi]
    exact (grad_bound I z).trans (by linarith [grad_pos I])

lemma trial_closed (I : Datum) (P : Density T) :
    IsClosed ({t | Trial I P t} ∩ Icc 0 T) := by
  let a (z : PhasePoint) := {r : Icc 0 T | P.f r z ≠ 0 → ‖z.2‖ ≤ speed I + 1}
  let b (z : PhasePoint) := {r : Icc 0 T | dn (P.phaseD r z) ≤ 2*grad I}
  have va (z) : IsClosed (a z) := by
    by_cases h : ‖z.2‖ ≤ speed I + 1
    · simp [a,h]
    have c : Continuous (fun r : Icc 0 T => P.f r z) :=
      P.fc.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        (fun r => ⟨r.property,trivial⟩)
    simpa only [a,h,imp_false,not_not,ne_eq] using isClosed_eq c (continuous_const (y:=0))
  have vb (z) : IsClosed (b z) := by
    have c : Continuous (fun r : Icc 0 T => P.phaseD r z) :=
      P.phaseC.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        (fun r => ⟨r.property,trivial⟩)
    exact isClosed_le (dn_cont.comp c) continuous_const
  have k := ((isClosed_iInter va).inter (isClosed_iInter vb)).isCompact
  have e : {t | Trial I P t} ∩ Icc 0 T =
      (Subtype.val : Icc 0 T → ℝ) '' ((⋂ z, a z) ∩ (⋂ z, b z)) := by
    ext r
    constructor
    · rintro ⟨h,t⟩
      exact ⟨⟨r,t⟩,⟨mem_iInter.mpr h.support,mem_iInter.mpr h.derivative⟩,rfl⟩
    · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
      exact ⟨⟨mem_iInter.mp h₁,mem_iInter.mp h₂⟩,x.property⟩
  rw [e]
  exact (k.image continuous_subtypeVal).isClosed

def Improved (I : Datum) (P : Density T) (t : ℝ) :=
  (∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ speed I+1/2) ∧
  ∀ z, dn (P.phaseD t z) ≤ Real.sqrt 2 * grad I

lemma improvement (P : Density T) (ht : t ∈ Icc 0 T)
    (hi : P.f 0 = I.p) (tw : t ≤ T₀ I) (h : ∀ s ∈ Icc 0 t, Trial I P s) :
    Improved I P t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  constructor
  · intro z hz
    rw [from_initial P ht hi] at hz
    have e := speed_step P ht o z (M:=force I) (by
      rw [uIcc_of_ge ht.1]
      exact fun r hr => force_bound (sub hr) hi (h _ hr))
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at e
    exact e.trans (add_le_add (speed_bound hz) (inc tw))
  · intro z
    have p := grad_pos I
    have a := slope_growth P ht hi
      (H:=slope I) (fun r hr => slope_bound (sub hr) hi (h _ hr))
    exact (grad_of_slope (L₀:=P.phaseD t) (P.phaseDeriv _ ht z) (by positivity) a).trans
      (improve tw)

lemma support_right (P : Density T) (ht : t ∈ Icc 0 T) (h : Improved I P t) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T → ∀ z, P.f s z ≠ 0 → ‖z.2‖ ≤ speed I+1 := by
  have a : Continuous (fun s => P.M*|t-s|) := by fun_prop
  have b : ∀ᶠ s in 𝓝 t, P.M*|t-s| < 1/2 :=
    a.continuousAt.eventually (gt_mem_nhds (by norm_num : P.M * |t-t| < 1/2))
  filter_upwards [b] with s e hs z ne
  have q := speed_step P hs ht z (M:=P.M)
    (fun r hr => P.be _ (uIcc_subset_Icc hs ht hr))
  have f := h.1 ((trajectories P hs).atPhase z t) (by rwa [along P hs z ht])
  linarith

lemma gradient_right (P : Density T) (ht : t ∈ Icc 0 T) (h : Improved I P t) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T → ∀ z, dn (P.phaseD s z) ≤ 2*grad I := by
  let K := closedBall (0:PhasePoint) P.c₀
  let g (p : ℝ × PhasePoint) := dn (P.phaseD p.1 p.2)
  have c : ContinuousOn g (Icc 0 T ×ˢ K) :=
    dn_cont.comp_continuousOn (P.phaseC.mono (prod_mono Subset.rfl (subset_univ _)))
  have u := (isCompact_Icc.prod (isCompact_closedBall 0 P.c₀)).uniformContinuousOn_of_continuous c
  obtain ⟨δ,dp,dv⟩ := Metric.uniformContinuousOn_iff.mp u _ (sub_pos.mpr (strict_grad I))
  filter_upwards [Metric.ball_mem_nhds t dp] with s ds hs z
  by_cases b : z ∈ K
  · have e := dv (s,z) ⟨hs,b⟩ (t,z) ⟨ht,b⟩ (by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using (mem_ball.mp ds))
    rw [Real.dist_eq,abs_lt] at e
    unfold g at e
    dsimp only at e
    linarith [h.2 z]
  · have e : P.phaseD s z = 0 := by_contra fun ne =>
      b (mem_closedBall_zero_iff.mpr (P.jetD.supp s hs z ne))
    have := grad_pos I
    simpa [e,dn] using (show 0 ≤ 2*grad I by positivity)

/-- Close both bootstrap assumptions by continuous induction, including
the right endpoint. The constants in the improved estimates are strict. -/
theorem bootstrap (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) : ∀ t ∈ Icc 0 T, Trial I P t := by
  suffices Icc 0 T ⊆ {t | Trial I P t} from fun _ ht => this ht
  refine (trial_closed I P).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (trial_zero P tp hi) ?_
  intro t ht h
  have a : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have q := improvement P a hi (a.2.trans tw) (fun _ hr => h hr)
  have z : Icc 0 T ∈ 𝓝[>] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht.2)] with s hs st
    exact ⟨ht.1.trans (le_of_lt hs),st⟩
  filter_upwards [z,(support_right P a q).filter_mono nhdsWithin_le_nhds,
    (gradient_right P a q).filter_mono nhdsWithin_le_nhds] with s hs f d
  exact ⟨f hs,d hs⟩

def phaseRadius (I : Datum) := I.solution.c₀ + (speed I + 1)

lemma phase_cap (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    ∀ z, P.f T z ≠ 0 → ‖z‖ ≤ phaseRadius I := by
  intro z ne
  have ht : T ∈ Icc 0 T := ⟨tp,le_rfl⟩
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,tp⟩
  have b := bootstrap P tp hi tw
  let U := trajectories P ht
  have cb : ∀ r ∈ Icc 0 T, ‖(U.atPhase z r).2‖ ≤ speed I+1 :=
    fun r hr => (b r hr).support _ (by rw [along P ht z hr]; exact ne)
  have p : ‖(U.atPhase z 0).1‖ ≤ I.solution.c₀ := by
    have h : I.solution.f 0 (U.atPhase z 0) ≠ 0 := by
      rw [I.solution_initial,← hi,along P ht z o]
      exact ne
    exact (norm_fst_le _).trans (I.solution.jet.supp 0 ⟨le_rfl,I.positive.le⟩ _ h)
  have v := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (U.equation z 0 o)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ (step_int P ht o z)] at v
  have j : ‖(U.atPhase z 0).1 - z.1‖ ≤ (speed I+1)*T := by
    rw [show (U.atPhase z 0).1 - z.1 = _ from sub_eq_iff_eq_add'.mpr v]
    have l : |0-T| = T := by rw [zero_sub,abs_neg,abs_of_nonneg tp]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (a:=T) (b:=0)
      (f:=fun r => (U.atPhase z r).2)
      (fun r hr => cb r (uIcc_subset_Icc ht o (uIoc_subset_uIcc hr)))).trans_eq (by rw [l])
  rw [norm_sub_rev] at j
  have e := (norm_le_norm_sub_add z.1 (U.atPhase z 0).1).trans (add_le_add j p)
  have sp := speed_nn I
  have up : T ≤ 1 := (tw.trans (half I)).trans (by norm_num)
  rw [Prod.norm_def,phaseRadius]
  exact max_le (e.trans (by nlinarith)) ((b _ ht).support z ne |>.trans
    (le_add_of_nonneg_left (zero_le_one.trans I.solution.hc₀)))

lemma accumulated (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in (0:ℝ)..T, P.D₀ t) ≤ slope I := by
  have h := bootstrap P tp hi tw
  rw [intervalIntegral.integral_of_le tp]
  have j : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  refine (setIntegral_mono_on ((gradient_integrable P tp).mono_set j)
    (integrableOn_const (C:=slope I) measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun r hr => slope_bound (j hr) hi (h _ (j hr)))).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le tp,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left (slope_pos I).le ((tw.trans (half I)).trans (by norm_num))

theorem exists_through (I : Datum) :
    ∃ P : Density (T₀ I), P.f 0 = I.p := by
  obtain ⟨δ,dp,step⟩ := C11.uniform_classical_restart I.compact I.regular
    (phaseRadius I) (slope I) (T₀ I)
  have iter (n : ℕ) : ∃ S : ℝ, 0 < S ∧ (T₀ I ≤ S ∨ n*δ ≤ S) ∧
      ∃ P : Density S, P.f 0 = I.p := by
    induction n with
    | zero =>
      exact ⟨I.time,I.positive,Or.inr (by simpa using I.positive.le),I.solution,I.solution_initial⟩
    | succ n ih =>
      obtain ⟨t,tp,h,P,hi⟩ := ih
      by_cases e : T₀ I ≤ t
      · exact ⟨t,tp,Or.inl e,P,hi⟩
      have le := (not_le.mp e).le
      obtain ⟨Q,f⟩ := step P tp.le le hi (phase_cap P tp.le hi le) (accumulated P tp.le hi le)
      refine ⟨t+δ,add_pos tp dp,Or.inr ?_,Q,(f _ ⟨le_rfl,tp.le⟩).trans hi⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_left (h.resolve_left e) _
  obtain ⟨n,hn⟩ := exists_nat_gt (T₀ I/δ)
  obtain ⟨s,_,h,Q,hi⟩ := iter n
  have a : T₀ I ≤ s := h.elim id (fun u => ((div_lt_iff₀ dp).mp hn).le.trans u)
  exact ⟨Q.shorten a,hi⟩

lemma weighted_cap (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) (ap : 0 ≤ a) :
    (∫ t in Icc 0 T, (t+a)*P.D₀ t) ≤ slope I*(T^2/2+T*a) := by
  have h := bootstrap P tp hi tw
  have c : Continuous (fun t : ℝ => (t+a)*slope I) := by fun_prop
  refine (setIntegral_mono_on (weighted P tp a) (c.integrableOn_Icc) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (slope_bound ht hi (h _ ht))
      (add_nonneg ht.1 ap))).trans_eq ?_
  rw [integral_mul_const,integral_add (show Continuous (fun t : ℝ => t) from continuous_id).integrableOn_Icc
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),setIntegral_const,
    Real.volume_real_Icc_of_le tp,smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le tp,integral_id]
  ring

lemma unshifted_cap (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in Icc 0 T, t*P.D₀ t) ≤ 1/128 := by
  have e := weighted_cap P tp hi tw (a:=0) le_rfl
  simp only [add_zero,mul_zero] at e
  linarith [square tw tp]

lemma shifted_cap (P : Density T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in Icc 0 T, (t+T)*P.D₀ t) ≤ 3/128 := by
  have e := weighted_cap P tp hi tw tp
  linarith [square tw tp]

/-- R12 Lemma 1.2 (l:window), with both versions of the field budget. -/
theorem lemma_1_2_window (I : Datum) :
    0 < T₀ I ∧ T₀ I ≤ 1/2 ∧
    ∃ P : Density (T₀ I), P.f 0 = I.p ∧ 
      (∀ t ∈ Icc 0 (T₀ I), Improved I P t ∧
        (∀ x, ‖selfField P.f t x‖ ≤ force I) ∧
        (∀ x, ‖fderiv ℝ (selfField P.f t) x‖ ≤ slope I) ∧ P.D₀ t ≤ slope I) ∧
      (∫ t in Icc 0 (T₀ I), t*P.D₀ t) ≤ 1/128 ∧
      (∫ t in Icc 0 (T₀ I), (t+T₀ I)*P.D₀ t) ≤ 3/128 := by
  obtain ⟨P,hi⟩ := exists_through I
  have p := positive I
  have j := bootstrap P p.le hi le_rfl
  refine ⟨p,half I,P,hi,?_,
    unshifted_cap P p.le hi le_rfl,shifted_cap P p.le hi le_rfl⟩
  exact fun t ht =>
    ⟨improvement P ht hi ht.2 (fun _ hr => j _ (Icc_subset_Icc_right ht.2 hr)),
      force_bound ht hi (j _ ht),operator_bound ht hi (j _ ht),slope_bound ht hi (j _ ht)⟩

end
end CoulombR12.Window
