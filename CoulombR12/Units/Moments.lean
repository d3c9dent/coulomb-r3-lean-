import CoulombR12.Units.Outcome

/-! All positive particle counts and the asymptotic Lᵖ assertion. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open CoulombR3.Section4.Quadratic CoulombR3.Section4.Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : Density T} {Q : Density S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
open CoulombR3.Section4.Units (Clock Regular array array_embed array_safe array_undo combined combined_nn frame stretch)

lemma confined_law (v : F.Valid12 P) (ht : t ∈ Icc 0 T) :
    confined (F.law t) P.c₀ := by
  have m : MeasurableSet {z : PhasePoint | ‖z‖ ≤ P.c₀} :=
    measurableSet_le measurable_norm measurable_const
  rw [confined,law,v.fit t ht,ae_iff]
  change phaseDensity (P.f t) {z : PhasePoint | ‖z‖ ≤ P.c₀}ᶜ = 0
  rw [phaseDensity,withDensity_apply _ m.compl]
  refine setLIntegral_eq_zero m.compl ?_
  intro z hz
  have e : P.f t z = 0 := by_contra fun ne => hz (P.jet.supp t ht z ne)
  simp [e]

lemma combined_cont [NeZero n] {A : Set (State n)} (np : 0 < (n:ℝ))
    (v : F.Valid12 P) (s : ∀ x ∈ A, x ∈ safe 0) (ht : t ∈ Icc 0 T) :
    Continuous (fun x : A => combined F x.val t) := by
  have := law_prob v ht
  have f := CoulombR3.Section4.Energy.fixed_on np s ht.1
  have p : Continuous (fun x : A => CoulombR3.Section4.Energy.pot (run x.val t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (CoulombR3.Section4.Energy.pot_c (safe_run np (s _ x.property) ht.1)).comp_of_eq f.continuousAt rfl
  have w : Continuous (fun x : A => F.observed x.val t ^ 2) :=
    ((assign_cont (n:=n) (confined_law v ht)).comp f).congr fun x =>
      (empirical_eq (inj_safe (safe_run np (s _ x.property) ht.1)) _).symm
  exact w.add ((((CoulombR3.Section4.Energy.kin_c n).comp f).sub continuous_const).abs.add (p.sub continuous_const).abs)

lemma of_flow_regular (G : FlowData a T) (np : 0 < (n:ℝ)) :
    Regular (ofFlow G) n := by
  have : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast np)⟩
  exact ⟨CoulombR12.Energy.region G.extended n, CoulombR12.Energy.region_meas _ _, CoulombR12.Energy.in_region _ _,
    fun x hx => ⟨hx.1,CoulombR12.Energy.combined_bdd G np hx⟩⟩

lemma peak_meas (v : F.Valid12 P) (np : 0 < (n:ℝ)) (p : Regular F n) :
    AEMeasurable F.peak (F.ensemble n) := by
  have : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast np)⟩
  obtain ⟨E,m,a,w⟩ := p
  rw [← Measure.restrict_eq_self_of_ae_mem a]
  apply aemeasurable_restrict_of_measurable_subtype m
  exact CoulombR3.Section4.Energy.sup_meas (F:=fun x : E => combined F x.val) (T:=T)
    (fun _ ht => combined_cont np v (fun x hx => (w _ hx).1) ht)
    (fun x => (w _ x.property).2)

lemma combined_up (v : F.Valid12 P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    combined (frame F h) (array b n x) t ≤ stretch b^2 * combined F x (b^3*t) := by
  unfold combined
  rw [errors_scale v h x ht,mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (observed_up v h x ht) _
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le (le_max_right ..) _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma peak_cap (v : F.Valid12 P) (h : Clock b T S) (x : State n)
    (e : BddAbove (combined F x '' Icc 0 T)) (ht : t ∈ Icc 0 S) :
    combined (frame F h) (array b n x) t ≤ stretch b^2 * F.peak x :=
  (combined_up v h x ht).trans
    (mul_le_mul_of_nonneg_left (le_csSup e ⟨_,h.mem ht,rfl⟩) (sq_nonneg _))

lemma regular_frame (v : F.Valid12 P) (h : Clock b T S) (p : Regular F n) :
    Regular (frame F h) n := by
  obtain ⟨E,m,a,w⟩ := p
  have j := pull_array v h n
  refine ⟨array b⁻¹ n ⁻¹' E,j.measurable m,j.quasiMeasurePreserving.ae a,?_⟩
  intro y hy
  let x := array b⁻¹ n y
  obtain ⟨s,e⟩ := w x hy
  rw [← show array b n x = y from array_undo h.pos y]
  refine ⟨array_safe h.pos s,stretch b^2 * F.peak x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact peak_cap v h x e ht

lemma peak_norm (v : F.Valid12 P) (h : Clock b T S) (p : Regular F n) :
    ∀ᵐ x ∂F.ensemble n, ‖(frame F h).peak (array b n x)‖ ≤ stretch b^2*‖F.peak x‖ := by
  obtain ⟨E,_,a,w⟩ := p
  filter_upwards [a] with x hx
  have e := (w x hx).2
  have bnd : BddAbove (combined (frame F h) (array b n x) '' Icc 0 S) :=
    ⟨stretch b^2 * F.peak x,by rintro _ ⟨t,ht,rfl⟩; exact peak_cap v h x e ht⟩
  have nn : 0 ≤ (frame F h).peak (array b n x) :=
    (combined_nn _ _ 0).trans (le_csSup bnd ⟨0,⟨le_rfl,h.stop.le⟩,rfl⟩)
  rw [Real.norm_of_nonneg nn]
  exact (CoulombR3.Section4.Energy.sup_le h.stop.le (fun t ht => peak_cap v h x e ht)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))

lemma integral_domination (v : F.Valid12 P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (hp : 0 < p) (e : Regular F n)
    (a : MemLp F.peak (ENNReal.ofReal p) (F.ensemble n)) :
    MemLp (frame F h).peak (ENNReal.ofReal p) ((frame F h).ensemble n) ∧
    (∫ y, ‖(frame F h).peak y‖^p ∂(frame F h).ensemble n) ≤
      (stretch b^2)^p * ∫ x, ‖F.peak x‖^p ∂F.ensemble n := by
  have m := array_law v h n
  have w := frame_valid (Q:=rescale P h) v h rfl
  have c := peak_meas w np (regular_frame v h e)
  have r := (CoulombR3.Section4.Energy.lp_real (peak_meas v np e) hp).mp a
  have j := r.const_mul ((stretch b^2)^p)
  let g (y : State n) := ‖(frame F h).peak y‖^p
  have dom : ∀ᵐ x ∂F.ensemble n, ‖(g ∘ array b n) x‖ ≤ (stretch b^2)^p * ‖F.peak x‖^p := by
    filter_upwards [peak_norm v h e] with x hx
    simp only [Function.comp_apply, g]
    rw [Real.norm_of_nonneg (by positivity),
      ← Real.mul_rpow (sq_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx hp.le
  have mg : AEMeasurable g ((frame F h).ensemble n) := c.norm.pow_const p
  have i : Integrable (g ∘ array b n) (F.ensemble n) :=
    j.mono' (mg.comp_quasiMeasurePreserving m.quasiMeasurePreserving).aestronglyMeasurable dom
  refine ⟨(CoulombR3.Section4.Energy.lp_real c hp).mpr ((m.integrable_comp_emb (array_embed h.pos n)).mp i),?_⟩
  rw [← m.integral_comp (array_embed h.pos n) g,← integral_const_mul]
  exact integral_mono_ae i j (dom.mono fun _ e => (le_abs_self _).trans e)

lemma power_limit (v : F.Valid12 P) (h : Clock b T S) (hp : 0 < p)
    (reg : ∀ {n : ℕ}, 0 < (n:ℝ) → Regular F n) (u : F.PowerLimit p) :
    (frame F h).PowerLimit p := by
  have a := u.1.and (eventually_gt_atTop (0:ℕ))
  have d := a.mono fun n e => integral_domination v h (by exact_mod_cast e.2) hp
    (reg (by exact_mod_cast e.2)) e.1
  have l := u.2.1.const_mul ((stretch b^2)^p)
  rw [mul_zero] at l
  have z : Tendsto (fun n => ∫ y, ‖(frame F h).peak y‖^p ∂(frame F h).ensemble n)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) (d.mono fun _ e => e.2) l
  refine ⟨d.mono (fun _ e => e.1),z,?_⟩
  have e := ENNReal.tendsto_ofReal (CoulombR3.Section4.Energy.zero_power z (show 0 < 1/p by positivity))
  rw [ENNReal.ofReal_zero] at e
  refine e.congr' ?_
  filter_upwards [d] with n i
  have m := i.1.aestronglyMeasurable.aemeasurable
  exact (CoulombR3.Section4.Energy.lp_integral m hp ((CoulombR3.Section4.Energy.lp_real m hp).mp i.1)).symm

theorem outcome (v : F.Valid12 P) (h : Clock b T S)
    (reg : ∀ {n : ℕ}, 0 < (n:ℝ) → Regular F n) (l : ε < η) (p : F.Outcome ε) :
    (frame F h).Outcome η :=
  ⟨rates v h l p,fun _ p1 p3 =>
    power_limit v h (zero_lt_one.trans_le p1) reg (p.moments _ p1 p3),
    fun k => fixed v h (p.fixed k)⟩

end
end CoulombR12.Units
