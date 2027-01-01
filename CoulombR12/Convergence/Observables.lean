import CoulombR12.Classical.Comparison
import CoulombR12.Convergence.Equation
import CoulombR12.Convergence.Moments

/-! Identify the estimates with the ATG observables in physical phase coordinates.
All finite particle numbers are included, even in the Lᵖ assertion. -/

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
open CoulombR3.Section4.Main (iid SolvesA solvesA OnEvent RatesOn MomentLimit PathLimit
    W₂ energyErrors peakLoss variation marginal_eq same_sup squared_eq forward atoms motion
    euclideanCosts wasserstein_eq kinLimit potLimit field coupled coupled_eq reference_eq uniformError
    pathDistance pathDistance_meas pathDistance_le window probability_of_mass)
open CoulombR3.Section4.Quadratic (confined)
open CoulombR12.Quadratic (supports)
open CoulombR12.Window (mass_one)
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : C11.Datum} {P : Density T} {F : Evolution T} {G : FlowData a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

variable {f₀ : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
  {Φ : ℝ → PhasePoint → PhasePoint} {hΦ : Continuous (uncurry Φ)}

lemma law_eq (h : F.Valid12 P) (ht : t ∈ Icc 0 T) :
    F.law t = phaseDensity (P.f t) := by rw [Evolution.law,h.fit t ht]

lemma initial_eq (h : F.Valid12 P) (tp : 0 ≤ T) (e : P.f 0 = f₀) :
    F.law 0 = phaseDensity f₀ := (law_eq h (left_mem_Icc.mpr tp)).trans (congrArg phaseDensity e)

lemma sample_eq (h : F.Valid12 P) (tp : 0 ≤ T) (e : P.f 0 = f₀) (n : ℕ) :
    F.ensemble n = iid f₀ n := by rw [ensemble,initial_eq h tp e]

lemma variation_eq (h : F.Valid12 P) (e : P.f 0 = f₀) (np : 0 < n) (kn : k ≤ n)
    (ht : t ∈ Icc 0 T) : F.distance kn t = variation f₀ P.f kn t := by
  rw [distance,variation,initial_eq h (ht.1.trans ht.2) e,law_eq h ht,marginal_eq _ np kn ht.1]

lemma continuum_integrals (h : (ofFlow G).Valid12 P) (ht : t ∈ Icc 0 T) :
    (Integrable (fun z : PhasePoint => ‖z.2‖^2 * P.f t z) ∧
      (ofFlow G).kinetic t = kinLimit (P.f t)) ∧
    (Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖) ∧
      (ofFlow G).potential t = potLimit (P.f t)) := by
  have i : Integrable CoulombR3.Section4.Energy.ke ((ofFlow G).law t) :=
    Energy.kin_law (B:=G.extended) ht
  have j : Integrable (uncurry CoulombR3.Section4.Energy.pe)
      (((ofFlow G).law t).prod ((ofFlow G).law t)) :=
    Energy.pe_int (B:=G.extended) ht
  unfold kinetic potential
  rw [law_eq h ht] at i j ⊢
  exact ⟨kinetic_eq P ht i,potential_eq P ht j⟩

lemma errors_eq (h : (ofFlow G).Valid12 P) (x : State n) (ht : t ∈ Icc 0 T) :
    (ofFlow G).errors x t = energyErrors P.f x t := by
  have e := continuum_integrals h ht
  rw [Evolution.errors,energyErrors,CoulombR3.Section4.Main.forward _ ht.1,e.1.2,e.2.2]
  rw [CoulombR3.Section4.Energy.kinetic_formula,CoulombR3.Section4.Energy.potential_formula]
  rfl

lemma actual_cost (h : (ofFlow G).Valid12 P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    (euclideanCosts (atoms (motion x t)) (phaseDensity (P.f t))).Nonempty ∧
    (ofFlow G).observed x t = W₂ P.f x t := by
  let _ : NeZero n := ⟨np.ne'⟩
  have hp : IsProbabilityMeasure ((ofFlow G).law t) := G.extended.hf_prob t ht
  have b : confined ((ofFlow G).law t) G.extended.C0 := supports (B:=G.extended) ht
  rw [Evolution.observed,W₂,CoulombR3.Section4.Main.forward _ ht.1,← law_eq h ht]
  exact wasserstein_eq (run x t) b

lemma combined_eq (h : (ofFlow G).Valid12 P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    Energy.combinedError G.extended x t = W₂ P.f x t ^ 2 + energyErrors P.f x t := by
  rw [← (actual_cost h np x ht).2,← errors_eq h x ht]
  rfl

lemma peak_eq (h : (ofFlow G).Valid12 P) (np : 0 < n) :
    ((ofFlow G).peak : State n → ℝ) = peakLoss P.f T :=
  funext fun x => same_sup fun _ ht => combined_eq h np x ht

lemma peak_bounded (h : (ofFlow G).Valid12 P) (e : P.f 0 = f₀) (np : 0 < n) :
    ∀ᵐ x ∂iid f₀ n, BddAbove ((fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) '' Icc 0 T) := by
  let _ : NeZero n := ⟨np.ne'⟩
  rw [← sample_eq h G.origin.2 e]
  filter_upwards [Energy.in_region G.extended n] with x hx
  have b := Energy.combined_bdd G (by exact_mod_cast np) hx
  rw [Set.EqOn.image_eq (show EqOn (Energy.combinedError G.extended x)
      (fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) (Icc 0 T)
      from fun _ ht => combined_eq h np x ht)] at b
  exact b

lemma on_event (h : (ofFlow G).Valid12 P) (cons : ∀ t ∈ Icc 0 T, (ofFlow G).Φ t = Φ t)
    (np : 0 < n) (g : (ofFlow G).Good ε c C x) : OnEvent P.f Φ T ε c C x := by
  have d (t) (ht : t ∈ Icc 0 T) : energyErrors P.f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε) :=
    (errors_eq h x ht).symm.le.trans (g.energy t ht)
  refine ⟨solvesA (by exact_mod_cast np) g.init,?_,?_,?_,?_,CoulombR3.Section4.Energy.sup_le G.origin.2 d,d⟩
  · rw [← squared_eq x cons]
    exact g.mean
  · intro t ht
    rw [← (actual_cost h np x ht).2]
    exact g.wasserstein t ht
  · intro t ht i
    rw [CoulombR3.Section4.Main.forward x ht.1]
    exact g.speed ht i
  intro t ht i j ne
  rw [CoulombR3.Section4.Main.forward x ht.1]
  exact g.apart t ht i j ne

theorem rates (h : (ofFlow G).Valid12 P) (e : P.f 0 = f₀)
    (cons : ∀ t ∈ Icc 0 T, (ofFlow G).Φ t = Φ t) (q : (ofFlow G).Outcome ε) :
    RatesOn f₀ P.f Φ T ε := by
  obtain ⟨c,C,d,cp,Cp,dp,b,tv⟩ := q.rates
  refine ⟨d,c,C,dp,cp,Cp,?_,?_⟩
  · intro n np
    obtain ⟨E,m,l,v⟩ := b n np
    rw [sample_eq h G.origin.2 e] at l
    exact ⟨E,m,l,fun x hx => on_event h cons np (v x hx)⟩
  intro n k kp kn
  have np : 0 < n := kp.trans kn
  rw [← same_sup (g:=(ofFlow G).distance kn) (fun _ ht => variation_eq h e np kn ht)]
  exact tv.supremum G.origin.2 kp kn

/-- The moment estimate is valid for each positive particle number, including
the finitely many sizes before any asymptotic probability bound becomes useful. -/
lemma peak_mem (G : FlowData a T) (np : 0 < n) (p1 : 1 ≤ p) (p3 : p < 3) :
    MemLp (ofFlow G).peak (ENNReal.ofReal p) ((ofFlow G).ensemble n) := by
  let _ : NeZero n := ⟨np.ne'⟩
  have m := Energy.peak_meas G n
  have b := Energy.peak_cap G n
  have i := Energy.dominated_initial G.extended m (Energy.coeff_pos G.extended).le p1 p3
    (b.mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2)
  exact (CoulombR3.Section4.Energy.lp_real m (zero_lt_one.trans_le p1)).mpr i.1

theorem moments (h : (ofFlow G).Valid12 P) (e : P.f 0 = f₀)
    (p1 : 1 ≤ p) (p3 : p < 3) (q : (ofFlow G).PowerLimit p) :
    MomentLimit f₀ P.f T p := by
  refine ⟨fun _ np => peak_bounded h e np,?_,q.2.1.congr' ?_,q.2.2.congr' ?_⟩
  · intro n np
    rw [← sample_eq h G.origin.2 e,← peak_eq h np]
    exact peak_mem G np p1 p3
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    rw [sample_eq h G.origin.2 e,peak_eq h np]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [sample_eq h G.origin.2 e,peak_eq h np]

theorem fixed_paths (h : F.Valid12 P) (ht : 0 ≤ T) (e : P.f 0 = f₀)
    (hΦ : Continuous (uncurry Φ)) (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t)
    (kp : 0 < k) (q : F.Fixed k) : PathLimit f₀ hΦ T k := by
  have m : IsProbabilityMeasure (phaseDensity f₀) := by rw [← e]; exact P.prob
  constructor
  · intro n kn
    have a := q.independent kn
    rw [sample_eq h ht e,pathLaw,initial_eq h ht e] at a
    rw [coupled_eq cons hΦ kn,reference_eq cons hΦ]
    exact a
  · intro n kn
    unfold uniformError
    rw [coupled_eq cons hΦ kn]
    exact (pathDistance_meas.comp ((CoulombR3.Section4.Marginal.paths_m T kn).prodMk
      (q.independent kn).measurable)).norm
  intro δ dp η ep
  have lp : 0 < Real.sqrt (2*(k:ℝ)) := by positivity
  filter_upwards [q.paths _ (div_pos dp lp) η ep] with n hn
  intro kn
  have a := hn kn
  rw [sample_eq h ht e] at a
  apply lt_of_le_of_lt _ a
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  apply (div_le_iff₀' lp).mpr
  change δ ≤ ‖pathDistance _ (coupled hΦ T kn x)‖ at hx
  rw [coupled_eq cons hΦ kn] at hx
  exact hx.trans (pathDistance_le ..)

/-- Equation (B) and the characteristic coupling. All statements refer to
one density and one flow on the entire initial interval. -/
structure Dynamics (f₀ : PhasePoint → ℝ) (P : Density T)
    (Φ : ℝ → PhasePoint → PhasePoint) : Prop where
  initial : P.f 0 = f₀
  unique : ∀ Q : Tower.First T, Q.f 0 = f₀ → ∀ t ∈ Icc 0 T, P.f t = Q.f t
  mass : ∀ t ∈ Icc 0 T, (∫ z, P.f t z) = 1
  poisson : ∀ t ∈ Icc 0 T, ∀ y, Integrable (fun u => rho (P.f t) u • coulombK (y-u)) ∧
    selfField P.f t y = field P.f t y
  vlasov : ∀ t ∈ Icc 0 T, ∀ z : PhasePoint,
    ∃ D : (ℝ × PhasePoint) →L[ℝ] ℝ,
      HasFDerivWithinAt (uncurry P.f) D (Icc 0 T ×ˢ univ) (t,z) ∧
      D (1,0) + D (0,z.2,0) + D (0,0,field P.f t z.1) = 0
  start : ∀ z, Φ 0 z = z
  ode : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => Φ s z)
    ((Φ t z).2,field P.f t (Φ t z).1) (Icc 0 T) t
  transport : ∀ t ∈ Icc 0 T,
    MeasurePreserving (Φ t) (phaseDensity f₀) (phaseDensity (P.f t))
  energy_integrable : ∀ t ∈ Icc 0 T,
    Integrable (fun z : PhasePoint => ‖z.2‖^2 * P.f t z) ∧
    Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖)
  costs_exist : ∀ n : ℕ, 0 < n → ∀ x : State n, ∀ t ∈ Icc 0 T,
    (euclideanCosts (atoms (motion x t)) (phaseDensity (P.f t))).Nonempty

theorem dynamics (I : C11.Datum) (h : (ofFlow G).Valid12 P) (tp : 0 < T)
    (e : P.f 0 = I.p) :
    Dynamics I.p P (ofFlow G).Φ := by
  refine ⟨e,fun Q a => C11.compare_first P Q (e.trans a.symm),fun _ ht => mass_one P ht,
    fun _ ht => convolution P ht,fun _ ht => equation_B P ht,h.start,?_,?_,?_,
    fun _ np x _ ht => (actual_cost h np x ht).1⟩
  · intro t ht z
    rw [← (convolution P ht _).2]
    exact characteristic_ode h z ht
  · intro t ht
    have r := h.transport t ht
    rw [initial_eq h tp.le e,law_eq h ht] at r
    exact r
  intro t ht
  have u := continuum_integrals h ht
  exact ⟨u.1.1,u.2.1⟩


theorem almost_sure_motion (I : C11.Datum) (n : ℕ) (np : 0 < n) :
    ∀ᵐ x ∂iid I.p n, SolvesA x := by
  obtain ⟨pos,cap,P,e,_⟩ := Window.lemma_1_2_window I
  let G : FlowData (Window.T₀ I) (Window.T₀ I) := ⟨P,pos,le_rfl,by linarith⟩
  have u := ofFlow_valid G P rfl rfl
  rw [← sample_eq u pos.le e]
  filter_upwards [show ∀ᵐ x ∂(ofFlow G).ensemble n, x ∈ safe 0 from
    Averages.safe_ae G.extended n] with x hx
  exact solvesA (by exact_mod_cast np) hx

end CoulombR12.Main
end
