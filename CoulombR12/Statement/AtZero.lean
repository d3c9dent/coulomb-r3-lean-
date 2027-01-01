import CoulombR12.Statement.Coupling

/-! Exact marginal identity and path coupling on the singleton interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

open Particles
open CoulombR3.Section4.Main (RatesOn OnEvent SolvesA meanSquare energyErrors W₂ variation
  iid motion marginalLaw MomentLimit PathLimit peakLoss reference coupled uniformError pathDistance
  probability_of_mass forward)
variable {n j : ℕ} {f₀ : PhasePoint → ℝ} {f g : ℝ → PhasePoint → ℝ}
    {Φ Ψ : ℝ → PhasePoint → PhasePoint} {ε p : ℝ}

open CoulombR3.Section3.Orbit
open CoulombR3.Section4.Averages (copies)
open CoulombR3.Section4.Marginal (select_preserve tv_le idle)
open CoulombR3.Section4.Quadratic (sq)
open CoulombR3.Section4.Main (trajectory_apply)

theorem motion_zero (np : 0 < n) (x : State n) : motion x 0 = x := by
  rw [CoulombR3.Section4.Main.forward _ le_rfl]
  by_cases h : x ∈ safe 0
  · exact (run_spec (by exact_mod_cast np) h).1
  exact idle h _

theorem variation_zero (prob : IsProbabilityMeasure (phaseDensity f₀)) (e : f 0 = f₀)
    (np : 0 < n) (kn : j ≤ n) : variation f₀ f kn 0 ≤ 0 := by
  have a : marginalLaw (phaseDensity f₀) kn 0 = copies (phaseDensity f₀) j := by
    unfold marginalLaw
    simp only [motion_zero np]
    exact (select_preserve (phaseDensity f₀) (Fin.castLEEmb kn).injective).map_eq
  rw [variation,a,e]
  exact tv_le (by intros; simp)

theorem zero_error (hΦ : Continuous (uncurry Φ)) (e : ∀ z, Φ 0 z = z)
    (kn : j ≤ n) (x : State n) : uniformError hΦ 0 kn x = 0 := by
  apply norm_eq_zero.mpr
  apply ContinuousMap.ext
  intro t
  have a : (t:ℝ) = 0 := le_antisymm t.property.2 t.property.1
  change Real.sqrt (∑ i, sq _ _) = (0:ℝ)
  suffices h : (∑ i, sq (CoulombR3.Section4.Marginal.paths 0 kn x i t)
      (coupled hΦ 0 kn x i t)) = 0 by rw [h,Real.sqrt_zero]
  apply Finset.sum_eq_zero
  intro i _
  have np := (Nat.zero_le i.val).trans_lt (i.isLt.trans_le kn)
  rw [trajectory_apply]
  change sq (motion x t (Fin.castLE kn i)) (Φ t (x (Fin.castLE kn i))) = 0
  rw [a,motion_zero np,e]
  simp [CoulombR3.Section4.Quadratic.sq]

theorem zero_paths (prob : IsProbabilityMeasure (phaseDensity f₀))
    (hΦ : Continuous (uncurry Φ)) (e : ∀ z, Φ 0 z = z) (j : ℕ) :
    PathLimit f₀ hΦ 0 j := by
  have m : Measurable (reference hΦ 0) :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      (hΦ.comp (continuous_const.prodMk continuous_id)).measurable
  have l : MeasurePreserving (reference hΦ 0) (phaseDensity f₀)
      ((phaseDensity f₀).map (reference hΦ 0)) := ⟨m,rfl⟩
  have := (Measure.isProbabilityMeasure_map_iff m.aemeasurable (μ := phaseDensity f₀)).mpr prob
  constructor
  · intro n kn
    exact (measurePreserving_pi (fun _ : Fin j => phaseDensity f₀)
      (fun _ => (phaseDensity f₀).map (reference hΦ 0))
      (f:=fun _ => reference hΦ 0) (fun _ => l)).comp
      (select_preserve (phaseDensity f₀) (Fin.castLEEmb kn).injective)
  · intro n kn
    rw [show uniformError hΦ 0 kn = fun _ => 0 from funext (zero_error hΦ e kn)]
    exact measurable_const
  intro δ dp η ep
  refine Eventually.of_forall fun n kn => ?_
  simpa [zero_error hΦ e,not_le.mpr dp] using ep

end
end CoulombR12.Statement
