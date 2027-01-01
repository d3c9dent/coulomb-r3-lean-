import CoulombR12.Classical.Density
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
open Box
variable {R L T s d : ℝ} {f : ℝ → PhasePoint → ℝ}
variable (P : Density T)
def shift (s : ℝ) (r : ℝ) := P.f (s+r)
theorem shifted (hs : 0 ≤ s) (hd : s+d ≤ T) (hr : P.c₀ ≤ R) (hl : P.cf ≤ L) :
    Mild (P.f s) R L d (shift P s) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans hd⟩
  have B : Box R L d (shift P s) := by
    refine ⟨⟨P.hcf.le.trans hl,?_,fun t ht z => (P.jet.bd _ (sub t ht) z).trans hl,
      fun t ht z hz => (P.jet.supp _ (sub t ht) z hz).trans hr⟩,?_⟩
    · exact P.fc.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
        (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)
    · intro t ht z w
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (P.phaseDeriv _ (sub t ht) y).hasFDerivWithinAt)
        (fun y _ => (P.derivBound _ (sub t ht) y).trans hl) convex_univ (mem_univ w) (mem_univ z)
  refine ⟨B,?_⟩
  intro t ht z
  unfold Picard.update
  rw [B.back_eq ht]
  let u := (B.flow ht).atPhase z
  have he : u t = z := (B.flow ht).initial ht _
  rcases ht.1.eq_or_lt with h0|h0
  · change P.f (s+t) z = P.f s (u 0)
    rw [h0,he,← h0,add_zero]
  let g := fun r => P.f (s+r) (u r)
  have hu : ContinuousOn u (Icc 0 t) := ((B.flow ht).continuousOn z).mono (Icc_subset_Icc_right ht.2)
  have hc : ContinuousOn g (Icc 0 t) := P.fc.comp
    ((continuousOn_const.add continuousOn_id).prodMk hu)
    (fun _ h => ⟨sub _ (Icc_subset_Icc_right ht.2 h),trivial⟩)
  have hv (r : ℝ) (h : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have ha : s+r ∈ Ioo 0 T := ⟨by linarith [h.1],by linarith [h.2,ht.2]⟩
    have hh := ((hasDerivAt_id' r).const_add s).prodMk
      (path_deriv B ht z (show r ∈ Ioo 0 d from ⟨h.1,h.2.trans_le ht.2⟩))
    rw [← P.vlasov _ ha (u r)]
    exact (P.derivative _ ha _).comp_hasDerivAt r hh
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hc hv
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr h0).ne')
  unfold g at hh
  rw [he,add_zero] at hh
  exact hh

theorem classical_unique (Q : Density T) (h0 : P.f 0 = Q.f 0) :
    ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  let R := 4 * max 1 (max P.c₀ Q.c₀)
  let L := 2 * max 1 (max P.cf Q.cf)
  have r : 4 ≤ R := by unfold R; linarith [le_max_left (1:ℝ) (max P.c₀ Q.c₀)]
  have l : 1 ≤ L := by unfold L; linarith [le_max_left (1:ℝ) (max P.cf Q.cf)]
  have rp : P.c₀ ≤ R/4 := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_left P.c₀ Q.c₀]
  have rq : Q.c₀ ≤ R := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_right P.c₀ Q.c₀,Q.hc₀]
  have lp : P.cf ≤ L/2 := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_left P.cf Q.cf]
  have lq : Q.cf ≤ L := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_right P.cf Q.cf,Q.hcf]
  let δ := (1/2)/K R L
  have hp := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → P.f t = Q.f t := by
    induction n with
    | zero =>
      intro t ht h
      rw [show t = 0 by simpa using le_antisymm (by simpa using h : t ≤ 0) ht.1]
      exact h0
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ] at h
      by_cases he : t ≤ n*δ
      · exact ih _ ht he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht.2⟩
      have eq := ih s hs le_rfl
      have a : Seed (P.f s) R L := by
        refine ⟨r,l,P.jet.slice hs,fun z => (P.jet.bd s hs z).trans (by linarith),
          fun z hz => (P.jet.supp s hs z hz).trans rp,?_⟩
        intro z w
        exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
          (fun y _ => (P.derivBound s hs y).trans lp) convex_univ (mem_univ w) (mem_univ z)
      have st : s+(t-s) ≤ T := by linarith [ht.2]
      have b := shifted Q hs.1 st rq lq
      rw [← eq] at b
      have hk : K R L*(t-s) ≤ 1/2 := by
        rw [mul_comm,← le_div_iff₀ hp]
        change t-s ≤ δ
        unfold s
        linarith
      have hh := Mild.unique a hk (shifted P hs.1 st (by linarith) (by linarith)) b
        (t-s) ⟨sub_nonneg.mpr (le_of_not_ge he),le_rfl⟩
      simpa [shift] using hh
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  exact step n t ht ((div_lt_iff₀ hδ).mp hn).le
variable (P : Density T)
theorem weighted_lip (t : ℝ) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖vector P.f t z - vector P.f t w‖ ≤ (1+P.D₀ t)*‖z-w‖ := by
  have hn := (norm_nonneg _).trans (P.bd t ht 0)
  have h : ‖selfField P.f t z.1-selfField P.f t w.1‖ ≤ P.D₀ t * ‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (P.de t ht x).hasFDerivWithinAt) (fun x _ => P.bd t ht x)
      convex_univ (mem_univ _) (mem_univ _)
  exact max_le ((show ‖z.2-w.2‖ ≤ ‖z-w‖ from le_max_right ..).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hn)))
    (h.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_max_left ..) (norm_nonneg _) (by positivity)))

theorem gradient_control (ht : 0 ≤ T) {C : ℝ} (hc : 0 ≤ C)
    (hinit : ∀ z w, ‖P.f 0 z-P.f 0 w‖ ≤ C * ‖z-w‖) (z w : PhasePoint) :
    ‖P.f T z-P.f T w‖ ≤ (C * Real.exp (T + ∫ t in (0:ℝ)..T, P.D₀ t))*‖z-w‖ := by
  have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have he : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  let U := H.toBox.flow he
  let x := U.atPhase z
  let y := U.atPhase w
  have hx : ContinuousOn x (Icc 0 T) := U.continuousOn z
  have hy : ContinuousOn y (Icc 0 T) := U.continuousOn w
  have hi : IntervalIntegrable P.D₀ volume 0 T := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact ((sup_integrable ht P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc)
  have hw : IntervalIntegrable (fun t => 1 + P.D₀ t) volume 0 T :=
    intervalIntegrable_const.add hi
  have hxy := (hx.sub hy).norm
  have hh := reverse_bound ht (norm_nonneg (z-w)) hw
    (fun t h => add_nonneg zero_le_one ((norm_nonneg _).trans (P.bd t h 0))) hxy ?_
  · rw [H.fixed T he z,H.fixed T he w,Picard.update,Picard.update,H.toBox.back_eq he,H.toBox.back_eq he]
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one] at hh
    exact (hinit (x 0) (y 0)).trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring))
  · intro t h
    have sub := uIcc_subset_Icc he h
    have ix := ((H.toBox.vi x hx).mono_set sub).intervalIntegrable (a := T) (b := t)
    have iy := ((H.toBox.vi y hy).mono_set sub).intervalIntegrable (a := T) (b := t)
    change ‖U.atPhase z t-U.atPhase w t‖ ≤ _
    rw [U.equation z t h,U.equation w t h,add_sub_add_comm,← intervalIntegral.integral_sub ix iy]
    refine (norm_add_le ..).trans (add_le_add_right ?_ _)
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [uIoc_of_ge h.2,intervalIntegral.integral_of_le h.2]
    have im := hw.mul_continuousOn (by rw [uIcc_of_le ht]; exact hxy)
    refine setIntegral_mono_on (by simpa [uIoc_of_ge h.2] using (ix.sub iy).norm.def')
      (im.def'.mono_set (by rw [uIoc_of_le ht]; exact Ioc_subset_Ioc_left h.1))
      measurableSet_Ioc (fun r hr => weighted_lip P r ⟨h.1.trans hr.1.le,hr.2⟩ _ _)
theorem overlap {T U : ℝ} (P : Density T) (Q : Density U)
    (h0 : P.f 0 = Q.f 0) : ∀ t ∈ Icc 0 (min T U), P.f t = Q.f t :=
  classical_unique (P.shorten (min_le_left T U)) (Q.shorten (min_le_right T U)) h0

/-- Uniform time of characteristic restart over all prefixes with the same
initial datum, support bound and integrated field gradient bound. -/
theorem uniform_restart {p : PhasePoint → ℝ} (hp : HasCompactSupport p)
    (hc : ContDiff ℝ 1 p) (S A U : ℝ) :
    ∃ R L δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : Density T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      Seed (P.f T) R L ∧ ∃ g, Mild (P.f T) R L δ g ∧ g 0 = P.f T ∧
        ∀ v, Mild (P.f T) R L δ v → ∀ t ∈ Icc 0 δ, g t = v t := by
  obtain ⟨R₀,L₀,a⟩ := seed_of_smooth hp hc
  let R := 4 * max 1 S
  let L := max L₀ (L₀*Real.exp (U+A))
  let δ := (1/2)/K R L
  have hk := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have he : K R L*δ ≤ 1/2 := by unfold δ; rw [mul_div_cancel₀ _ hk.ne']
  refine ⟨R,L,δ,hδ,?_⟩
  intro T P ht hu h0 hs hi
  have l := a.l
  have B : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
      shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have ht' : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have seed : Seed (P.f T) R L := by
    refine ⟨by unfold R; linarith [le_max_left (1:ℝ) S],l.trans (le_max_left ..),
      P.jet.slice ht',?_,?_,?_⟩
    · intro z
      rw [B.fixed T ht' z,Picard.update,congrFun h0 (B.toBox.back T z)]
      exact (a.bd _).trans (le_max_left ..)
    · intro z hz
      unfold R
      linarith [hs z hz, le_max_right (1:ℝ) S]
    · intro z w
      refine (gradient_control P ht (C := L₀/2) (by linarith)
        (by rw [h0]; exact a.lip) z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hh := Real.exp_le_exp.mpr (add_le_add hu hi)
      unfold L
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ L₀ by linarith),
        le_max_right L₀ (L₀*Real.exp (U+A))]
  obtain ⟨g,h,eq,_⟩ := seed.limit_exists he
  have H : Mild (P.f T) R L δ g := ⟨h,eq⟩
  exact ⟨seed,g,H,H.initial hδ.le,fun _ k => Mild.unique seed he H k⟩
end
end CoulombR12.C11
