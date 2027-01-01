import CoulombR12.Convergence.Observables
import CoulombR12.Convergence.Joined

/-! R12, conclusions of the main theorem on a normalized interval from the
original-label estimate, and the unconditional explicit time window. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit probability_of_mass window)
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 80000

variable {T a ε : ℝ} {f₀ : PhasePoint → ℝ} {Φ : ℝ → PhasePoint → PhasePoint}

structure Conclusions (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ)
    (hΦ : Continuous (uncurry Φ)) (T ε : ℝ) : Prop where
  rates : RatesOn f₀ f Φ T ε
  moments : ∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ f T p
  paths : ∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k

/-- Deduction of all three conclusions. In particular this proof does not invoke
the short-time estimates. The analytic input is the indicated part of (p:rates). -/
theorem from_trajectory_estimate (G : FlowData a T)
    (e : G.f 0 = f₀) (ep : 0 < ε) (small : ε < 1/12)
    (input : Rates.Input G ε) {H : Continuous (uncurry Φ)}
    (agree : ∀ t ∈ Icc 0 T, G.Φ t = Φ t) :
    Conclusions f₀ G.f H T ε := by
  have h := ofFlow_valid G G.toDensity rfl rfl
  have o := (joined G G.toDensity rfl ep small input).2
  exact ⟨Main.rates h e agree o,fun p p1 p3 => Main.moments h e p1 p3 (o.moments p p1 p3),
    fun k kp => Main.fixed_paths h G.origin.2 e H agree kp (o.fixed k)⟩

/-- The strict field criterion is sufficient on any normalized classical interval. -/
theorem admissible (I : C11.Datum) (P : Density T)
    (e : P.f 0 = I.p) (p : 0 < T) (s : T ≤ 1)
    (b : (∫ t in Icc 0 T, t * P.D₀ t) < 1/16) :
    ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
      Main.Dynamics I.p P Φ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/12 → Conclusions I.p P.f hΦ T ε := by
  obtain ⟨a,ha,hat,bud⟩ := Window.eventually_budget P p b
  let G : FlowData a T := ⟨P,ha,hat,s⟩
  have h := ofFlow_valid G P rfl rfl
  exact ⟨G.Φ,G.joint,Main.dynamics I h p e,fun _ ep sm =>
    from_trajectory_estimate G e ep sm (Rates.small G ep bud) (fun _ _ => rfl)⟩

/-- All subintervals use a single physical solution and a single flow. -/
theorem all_intervals (I : C11.Datum) :
    0 < window I.p ∧
    ∃ P : Density (window I.p), ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ hΦ : Continuous (uncurry Φ), Main.Dynamics I.p P Φ ∧
      ∀ T : ℝ, 0 < T → T ≤ window I.p →
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn I.p P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit I.p P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit I.p hΦ T k) := by
  rw [show window I.p = Window.T₀ I from rfl]
  obtain ⟨pos,cap,P,e,_⟩ := Window.lemma_1_2_window I
  let H : FlowData (Window.T₀ I) (Window.T₀ I) := ⟨P,pos,le_rfl,by linarith⟩
  have whole := ofFlow_valid H P rfl rfl
  refine ⟨pos,P,H.Φ,H.joint,Main.dynamics I whole pos e,?_⟩
  intro T tp st
  let G : FlowData T T := ⟨P.shorten st,tp,le_rfl,by linarith⟩
  have h := ofFlow_valid G (P.shorten st) rfl rfl
  have agree : ∀ t ∈ Icc 0 T, G.Φ t = H.Φ t :=
    fun _ ht => Main.characteristic_agrees whole st h ht
  have bud : (∫ t in Icc 0 T, (t+T) * G.D₀ t) ≤ 1/16 :=
    (Window.shifted_cap (P.shorten st) tp.le e st).trans (by norm_num)
  have q (ε : ℝ) (ep : 0 < ε) (sm : ε < 1/12) : Conclusions (Φ:=H.Φ) I.p P.f H.joint T ε :=
    from_trajectory_estimate G e ep sm (Rates.small G ep bud) agree
  have w := q (1/24) (by norm_num) (by norm_num)
  exact ⟨fun ε ep sm => (q ε ep sm).rates,w.moments,w.paths⟩

/-- R12 on the explicit interval (C), for compactly supported C¹,¹ data.
The motion and the product law are exactly the ATG objects. -/
theorem mean_field_explicit_window (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    0 < window f₀ ∧
    ∃ P : Density (window f₀), ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ hΦ : Continuous (uncurry Φ), Main.Dynamics f₀ P Φ ∧
      ∀ T : ℝ, 0 < T → T ≤ window f₀ →
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  exact ⟨Main.almost_sure_motion I,all_intervals I⟩

end
end CoulombR12
