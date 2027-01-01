import CoulombR12.Units.Moments

/-! The original ATG observables on an arbitrary unscaled classical interval.
Integrability at a fixed time uses only the corresponding single phase density. -/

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
namespace CoulombR12.Physical
open CoulombR12.Main (law_eq initial_eq sample_eq variation_eq kinetic_eq potential_eq Dynamics equation_B characteristic_ode convolution fixed_paths)
open CoulombR3.Section4.Units (Regular combined)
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

open Metric
lemma continuum_integrals (h : F.Valid12 P) (ht : t ∈ Icc 0 T) :
    (Integrable (fun z : PhasePoint => ‖z.2‖^2 * P.f t z) ∧
      F.kinetic t = kinLimit (P.f t)) ∧
    (Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖) ∧
      F.potential t = potLimit (P.f t)) := by
  have c : HasCompactSupport (P.f t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 P.c₀) (fun z hz => mem_closedBall_zero_iff.mpr (P.jet.supp t ht z hz))
  let I : C11.Datum := ⟨P.f t,c,C11.at_time P ht,P.nonneg t ht,
    probability_of_mass (P.nonneg t ht) (mass_one P ht)⟩
  obtain ⟨pos,cap,Q,e,_⟩ := Window.lemma_1_2_window I
  let H : FlowData (Window.T₀ I) (Window.T₀ I) := ⟨Q,pos,le_rfl,by linarith⟩
  have w := ofFlow_valid H Q rfl rfl
  have eq : F.law t = (ofFlow H).law 0 := (law_eq h ht).trans (Main.initial_eq w pos.le e).symm
  have i : Integrable CoulombR3.Section4.Energy.ke (F.law t) := by
    rw [eq]
    exact Energy.kin_law (B:=H.extended) H.origin
  have j : Integrable (uncurry CoulombR3.Section4.Energy.pe) ((F.law t).prod (F.law t)) := by
    rw [eq]
    exact Energy.pe_int (B:=H.extended) H.origin
  unfold kinetic potential
  rw [law_eq h ht] at i j ⊢
  exact ⟨kinetic_eq P ht i,potential_eq P ht j⟩

lemma errors_eq (h : F.Valid12 P) (x : State n) (ht : t ∈ Icc 0 T) :
    F.errors x t = energyErrors P.f x t := by
  have e := continuum_integrals h ht
  rw [Evolution.errors,energyErrors,CoulombR3.Section4.Main.forward _ ht.1,e.1.2,e.2.2]
  rw [CoulombR3.Section4.Energy.kinetic_formula,CoulombR3.Section4.Energy.potential_formula]
  rfl

lemma actual_cost (h : F.Valid12 P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    (euclideanCosts (atoms (motion x t)) (phaseDensity (P.f t))).Nonempty ∧
    F.observed x t = W₂ P.f x t := by
  let _ : NeZero n := ⟨np.ne'⟩
  have hp := Units.law_prob h ht
  have b := Units.confined_law h ht
  rw [Evolution.observed,W₂,CoulombR3.Section4.Main.forward _ ht.1,← law_eq h ht]
  exact wasserstein_eq (run x t) b

lemma combined_eq (h : F.Valid12 P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    combined F x t = W₂ P.f x t ^ 2 + energyErrors P.f x t := by
  rw [← (actual_cost h np x ht).2,← errors_eq h x ht]
  rfl

lemma peak_eq (h : F.Valid12 P) (np : 0 < n) :
    (F.peak : State n → ℝ) = peakLoss P.f T :=
  funext fun x => same_sup fun _ ht => combined_eq h np x ht

lemma peak_bounded (h : F.Valid12 P) (tp : 0 ≤ T) (e : P.f 0 = f₀)
    (np : 0 < n) (reg : Regular F n) :
    ∀ᵐ x ∂iid f₀ n, BddAbove ((fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) '' Icc 0 T) := by
  rw [← sample_eq h tp e]
  obtain ⟨E,_,he,r⟩ := reg
  filter_upwards [he] with x hx
  exact (Set.EqOn.image_eq (show EqOn (combined F x)
      (fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) (Icc 0 T)
      from fun _ ht => combined_eq h np x ht)) ▸ (r x hx).2

lemma on_event (h : F.Valid12 P) (tp : 0 ≤ T) (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t)
    (np : 0 < n) (g : F.Good ε c C x) : OnEvent P.f Φ T ε c C x := by
  have d (t) (ht : t ∈ Icc 0 T) : energyErrors P.f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε) :=
    (errors_eq h x ht).symm.le.trans (g.energy t ht)
  refine ⟨solvesA (by exact_mod_cast np) g.init,?_,?_,?_,?_,CoulombR3.Section4.Energy.sup_le tp d,d⟩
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

theorem rates (h : F.Valid12 P) (e : P.f 0 = f₀)
    (tp : 0 ≤ T) (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t) (q : F.Outcome ε) :
    RatesOn f₀ P.f Φ T ε := by
  obtain ⟨c,C,d,cp,Cp,dp,b,tv⟩ := q.rates
  refine ⟨d,c,C,dp,cp,Cp,?_,?_⟩
  · intro n np
    obtain ⟨E,m,l,v⟩ := b n np
    rw [sample_eq h tp e] at l
    exact ⟨E,m,l,fun x hx => on_event h tp cons np (v x hx)⟩
  intro n k kp kn
  have np : 0 < n := kp.trans kn
  rw [← same_sup (g:=F.distance kn) (fun _ ht => variation_eq h e np kn ht)]
  exact tv.supremum tp kp kn

theorem moments (h : F.Valid12 P) (e : P.f 0 = f₀)
    (tp : 0 ≤ T) (reg : ∀ {n : ℕ}, 0 < n → Regular F n)
    (mem : ∀ {n : ℕ}, 0 < n → MemLp F.peak (ENNReal.ofReal p) (F.ensemble n)) (q : F.PowerLimit p) :
    MomentLimit f₀ P.f T p := by
  refine ⟨fun _ np => peak_bounded h tp e np (reg np),?_,q.2.1.congr' ?_,q.2.2.congr' ?_⟩
  · intro n np
    rw [← sample_eq h tp e,← peak_eq h np]
    exact mem np
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    rw [sample_eq h tp e,peak_eq h np]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [sample_eq h tp e,peak_eq h np]

theorem dynamics (I : C11.Datum) (h : F.Valid12 P) (tp : 0 < T)
    (e : P.f 0 = I.p) :
    Dynamics I.p P F.Φ := by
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


theorem conclusions (h : F.Valid12 P) (tp : 0 ≤ T) (e : P.f 0 = f₀)
    (reg : ∀ {n : ℕ}, 0 < n → Regular F n)
    (mem : ∀ {p : ℝ}, 1 ≤ p → p < 3 → ∀ {n : ℕ}, 0 < n →
        MemLp F.peak (ENNReal.ofReal p) (F.ensemble n))
    (q : F.Outcome ε) : Conclusions (Φ:=F.Φ) f₀ P.f F.joint T ε :=
  ⟨rates h e tp (fun _ _ => rfl) q,
    fun p p1 p3 => moments h e tp reg (mem p1 p3) (q.moments p p1 p3),
    fun k kp => Main.fixed_paths h tp e F.joint (fun _ _ => rfl) kp (q.fixed k)⟩

end CoulombR12.Physical
end
