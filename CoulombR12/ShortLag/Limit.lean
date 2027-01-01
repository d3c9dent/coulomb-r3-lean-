import CoulombR12.ShortLag.Peak

/-! Integrated lag estimate with an arbitrarily long background interval and local observation dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Lag
open VelocityTest hiding slice
open TreeVolume hiding slice
open scoped ContDiff Interval
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ Kick.span B)
    (d₁ : 0 < gap c τ i)

def dates (B : ExtendedBackground) (L : RoughSpatialField) (C D : ℝ) (τ : V → ℝ) :=
  Lag.window B C D τ ∧ ∀ i j, |τ i-τ j| ≤ Local.localTime L.lip

lemma dates_m : MeasurableSet {τ : V → ℝ | dates B L C D τ} := by
  simp only [dates,ofPred_and,ofPred_forall]
  exact window_m.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)).abs measurable_const)

def bill (B : ExtendedBackground) (L : RoughSpatialField) (c : Circuit V)
    (C R D : ℝ) (p q : V → ℝ) :=
  ∫⁻ τ in {τ | dates B L C D τ}, ∫⁻ P in boxPhase R V, ∏ i, edgeW B L c C p q P τ i

include g
lemma formula : bill B L c C R D p q =
    ∫⁻ τ, {τ | dates B L C D τ}.indicator (phaseMass B L c C R p q) τ := by
  rw [lintegral_indicator dates_m]
  exact lintegral_congr (fun _ => same_integral g)

include hr
lemma integral_le (data : ShortTwo.Preserves B L) (c : Circuit V) (pd : 0 < D) :
    bill B L c C R D p q ≤ ENNReal.ofReal
      (constant B L C R (Fintype.card V) * D^((Fintype.card V:ℤ)-4)) := by
  obtain ⟨i,j,k,e⟩ := extremes q c.size
  rw [formula g,←normalize pd c.size]
  refine time_cost (phaseMass_m.indicator dates_m) pd (div_pos (g.vel i) (g.vel j))
    (gap_nn g B L _) g.cp (c.after_ne (c.after i)).symm ?_ ?_
  · intro τ h
    by_contra no
    exact h (indicator_of_notMem (show τ ∉ {ρ | dates B L C D ρ} from fun v => no v.1) _)
  intro τ
  by_cases h : dates B L C D τ
  · rw [indicator_of_mem h]
    exact by_gap g hr data h.2 e pd h.1
  rw [indicator_of_notMem h]
  exact bot_le

/-- §3.14, l:lag. Edge scales can repeat. The integration domain includes both
signs of time. The same constant works for every gap and every assignment of scales. -/
theorem lag (data : ShortTwo.Preserves B L) (c : Circuit V)
    (pd : 0 < D) (ld : D ≤ 1) :
    bill B L c C R D p q ≤ ENNReal.ofReal
      (constant B L C R (Fintype.card V) * D^((Fintype.card V:ℤ)-4)) ∧
    bill B L c C R D p q ≤ ENNReal.ofReal
      (constant B L C R (Fintype.card V) / D) := by
  have f := integral_le g hr data c pd
  refine ⟨f,f.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_eq_mul_inv,←zpow_neg_one]
  apply mul_le_mul_of_nonneg_left _ (constant_nn g)
  rw [←Real.rpow_intCast,←Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_ge pd ld (by exact_mod_cast (show (-1:ℤ) ≤ (Fintype.card V:ℤ)-4 by have := c.size;omega))

end
end CoulombR12.ShortLag
