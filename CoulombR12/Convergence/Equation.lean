import CoulombR12.Convergence.Evolution
import CoulombR12.Classical.Window

/-! The Vlasov equation on the closed time interval and the physical energy integrals. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.MeanField CoulombR3.Section4.MeanField.Evolution
open CoulombR3.Section4.InitialWindow (rho)
namespace CoulombR12.Main

open CoulombR3.Section4.Main (continuous_curve probability_of_mass restrictFlow field spatial weighted_integral kinLimit potLimit)
open CoulombR12.Window (mild velocity_int mass_one rho_c1 rho_nn)
open Picard.Box hiding field spatial
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : C11.Datum} {P : Density T} {F : Evolution T} {G : FlowData a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

variable {f₀ : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
  {Φ : ℝ → PhasePoint → PhasePoint} {hΦ : Continuous (uncurry Φ)}

/-- The derivative at each endpoint is taken from inside the given closed interval. -/
theorem characteristic_ode (h : F.Valid12 P) (z : PhasePoint) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => F.Φ s z)
      ((F.Φ t z).2,selfField P.f t (F.Φ t z).1) (Icc 0 T) t := by
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have c := (mild P).toBox.vc _ (continuous_curve F z).continuousOn
  have j := c.integrableOn_Icc (μ := volume)
  have m := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem j.aestronglyMeasurable
    (self_mem_nhdsWithin (s:=Icc 0 T) (a:=t))
  have d := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T)
    (j.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
    m (c t ht)).const_add z
  exact d.congr (fun _ hs => h.ode _ hs z) (h.ode _ ht z)

lemma within_right (h : F.Valid12 P) (z : PhasePoint) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => F.Φ s z) (vector P.f t (F.Φ t z)) (Ici t) t :=
  (characteristic_ode h z (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

lemma valid_on (h : F.Valid12 P) (st : S ≤ T) :
    (restrictFlow F S).Valid12 (P.shorten st) :=
  ⟨fun _ ht => h.fit _ (Icc_subset_Icc_right st ht),h.start,
    fun _ ht => h.ode _ (Icc_subset_Icc_right st ht),
    fun _ ht => h.volume _ (Icc_subset_Icc_right st ht),
    fun _ ht => h.transport _ (Icc_subset_Icc_right st ht)⟩

/-- No choice of a short-time representative can change the coupled characteristic. -/
theorem characteristic_agrees {H : Evolution S} (h : F.Valid12 P) (st : S ≤ T)
    (u : H.Valid12 (P.shorten st)) (ht : t ∈ Icc 0 S) : H.Φ t = F.Φ t := by
  let Q := P.shorten st
  let L : ℝ≥0 := ⟨Box.K Q.c₀ Q.cf,(kp _ _).le⟩
  have l (s : ℝ) (hs : s ∈ Ico 0 S) : LipschitzOnWith L (vector Q.f s) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    rw [dist_eq_norm,dist_eq_norm]
    exact (mild Q).toBox.vlip s (Ico_subset_Icc_self hs) z w
  funext z
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) l
    (continuous_curve H z).continuousOn (fun _ a => within_right u z a) (fun _ _ => trivial)
    (continuous_curve F z).continuousOn (fun _ a => within_right (valid_on h st) z a)
    (fun _ _ => trivial) ((u.start z).trans (h.start z).symm) ht

lemma convolution (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun y => rho (P.f t) y • coulombK (x-y)) ∧
    selfField P.f t x = field P.f t x := by
  let g (z : PhasePoint) := P.f t z • coulombK (x-z.1)
  have j : Integrable g (volume.prod volume) := P.poisson_int ht x
  have e : (fun y => rho (P.f t) y • coulombK (x-y)) =
      fun y : R3 => ∫ v : R3, g (y,v) := by
    funext y
    exact (integral_smul_const _ _).symm
  unfold field
  rw [e]
  exact ⟨j.integral_prod_left,integral_prod g j⟩

def timePart (P : Density T) (t : ℝ) (z : PhasePoint) :=
  -(P.phaseD t z (vector P.f t z))

lemma time_cont (P : Density T) : Tower.S 0 T (timePart P) := by
  rw [Tower.S]
  have c : Continuous (fun p : ℝ × PhasePoint => (p.1,p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have maps : MapsTo (fun p : ℝ × PhasePoint => (p.1,p.2.1))
      (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ h => ⟨h.1,trivial⟩
  have h := P.ce.comp c.continuousOn maps
  have u : Continuous (fun p : ℝ × PhasePoint => p.2.2) := continuous_snd.snd
  have a := u.continuousOn.prodMk h
  have b := (P.phaseC.clm_apply a).neg
  exact b

lemma time_deriv (P : Density T) : Tower.DT T P.f (timePart P) := by
  intro t ht z
  have v := (P.derivative t ht z).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have a : HasFDerivAt (P.f t) ((P.df t z).comp (ContinuousLinearMap.inr ℝ ℝ PhasePoint)) z :=
    (P.derivative t ht z).comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have e := (P.phaseDeriv t (Ioo_subset_Icc_self ht) z).unique a
  refine v.congr_deriv ?_
  rw [timePart,e,eq_neg_iff_add_eq_zero]
  change P.df t z (1,0) + P.df t z (0,vector P.f t z) = 0
  rw [← map_add]
  simpa [vector] using P.vlasov t ht z

/-- The closed-interval differential of the density solves (B) even at t = 0,T.
The displayed sum separates the partial time, position and velocity derivatives. -/
theorem equation_B (P : Density T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ∃ D : (ℝ × PhasePoint) →L[ℝ] ℝ,
      HasFDerivWithinAt (uncurry P.f) D (Icc 0 T ×ˢ univ) (t,z) ∧
      D (1,0) + D (0,z.2,0) + D (0,0,field P.f t z.1) = 0 := by
  have sp := Tower.buildS (n:=0) P.fc P.phaseDeriv (by rw [Tower.S]; exact P.phaseC)
  have a := Tower.total sp (time_cont P) (time_deriv P) (t,z) ⟨ht,trivial⟩
  dsimp only at a
  rw [(P.phaseDeriv t ht z).fderiv] at a
  refine ⟨_,a,?_⟩
  rw [← (convolution P ht z.1).2,← map_add,← map_add]
  simp [Tower.totalMap,timePart,vector]

lemma position_law (P : Density T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving Prod.fst (phaseDensity (P.f t)) (spatial (P.f t)) := by
  have a := (P.jet.slice ht).measurable.ennreal_ofReal
  have e (g : R3 → ℝ≥0∞) (m : Measurable g) :
      (∫⁻ x, g x ∂(phaseDensity (P.f t)).map Prod.fst) =
        ∫⁻ x, ENNReal.ofReal (rho (P.f t) x)*g x := by
    have a₁ : Measurable (fun z : PhasePoint => g z.1) := m.comp measurable_fst
    rw [lintegral_map m measurable_fst,phaseDensity,
      lintegral_withDensity_eq_lintegral_mul _ a a₁,
      Measure.volume_eq_prod R3 R3,lintegral_prod _ (a.mul a₁).aemeasurable]
    apply lintegral_congr
    intro x
    have b : Measurable (fun v : R3 => ENNReal.ofReal (P.f t (x,v))) :=
      a.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ v : R3, ENNReal.ofReal (P.f t (x,v)) * g x) = _
    rw [lintegral_mul_const _ b,rho,ofReal_integral_eq_lintegral_ofReal (velocity_int P ht x)
      (Eventually.of_forall fun v => P.nonneg t ht (x,v))]
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [← lintegral_indicator_one hs,e (s.indicator 1) (measurable_const.indicator hs),spatial,
    withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [h]

lemma kinetic_eq (P : Density T) (ht : t ∈ Icc 0 T)
    (hi : Integrable CoulombR3.Section4.Energy.ke (phaseDensity (P.f t))) :
    Integrable (fun z : PhasePoint => ‖z.2‖^2*P.f t z) ∧
    (∫ z, CoulombR3.Section4.Energy.ke z ∂phaseDensity (P.f t)) = kinLimit (P.f t) := by
  obtain ⟨j,e⟩ := weighted_integral (P.jet.slice ht).measurable (P.nonneg t ht) hi
  have g : (fun z : PhasePoint => P.f t z*CoulombR3.Section4.Energy.ke z) =
      fun z => (1/2:ℝ)*(‖z.2‖^2*P.f t z) := by
    funext z
    unfold CoulombR3.Section4.Energy.ke
    ring
  rw [g] at j e
  refine ⟨?_,e.trans (integral_const_mul ..)⟩
  exact (j.const_mul 2).congr (Eventually.of_forall fun z => by dsimp; ring)

lemma potential_eq (P : Density T) (ht : t ∈ Icc 0 T)
    (hi : Integrable (uncurry CoulombR3.Section4.Energy.pe) ((phaseDensity (P.f t)).prod (phaseDensity (P.f t)))) :
    Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖) ∧
    (1/2:ℝ) * (∫ q, CoulombR3.Section4.Energy.pe q.1 q.2 ∂(phaseDensity (P.f t)).prod (phaseDensity (P.f t))) =
      potLimit (P.f t) := by
  have := probability_of_mass (P.nonneg t ht) (mass_one P ht)
  let g (q : R3 × R3) := ‖q.1-q.2‖⁻¹
  have m : Measurable g := by unfold g; fun_prop
  have u := (position_law P ht).prod (position_law P ht)
  have j := (u.integrable_comp m.aestronglyMeasurable).mp hi
  have e := CoulombR3.Section4.Energy.moved u m
  let f (q : R3 × R3) := rho (P.f t) q.1 * rho (P.f t) q.2
  have c := (rho_c1 P ht).continuous.measurable
  have mf : Measurable f := (c.comp measurable_fst).mul (c.comp measurable_snd)
  have nn (q) : 0 ≤ f q := mul_nonneg (rho_nn P ht _) (rho_nn P ht _)
  have v : (spatial (P.f t)).prod (spatial (P.f t)) =
      volume.withDensity (fun q => ENNReal.ofReal (f q)) := by
    rw [spatial,prod_withDensity c.ennreal_ofReal c.ennreal_ofReal,Measure.volume_eq_prod R3 R3]
    simp only [f,ENNReal.ofReal_mul (rho_nn P ht _)]
  rw [v] at j e
  obtain ⟨a,b⟩ := weighted_integral mf nn j
  simp only [potLimit,div_eq_mul_inv]
  exact ⟨a,congrArg ((1/2:ℝ)*·) (e.trans b)⟩

end CoulombR12.Main
end
