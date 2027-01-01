import CoulombR12.ShortLag.Scaled

/-! Localization of ATG LagPeak to times separated by at most the local flow time. -/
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

include g hr in
lemma by_gap (data : ShortTwo.Preserves B L)
    (short : ∀ x y, |τ x-τ y| ≤ Local.localTime L.lip)
    (e : Extremes q i j k) (pd : 0 < D) (h : window B C D τ) :
    phaseMass B L c C R p q τ ≤
      kernel (gapConst B L C R (Fintype.card V)) D (q i/q j)
        (τ (c.after (c.after i))-τ (c.after i)) := by
  obtain ⟨l,u,v⟩ := peak_gap g c e pd h.2.1
  have w : 0 < weighted c q τ l := mul_pos u (lt_min (g.vel _) (g.vel _))
  exact (scaled g hr h.1 u data short e.high ⟨k,rfl⟩).trans (ENNReal.ofReal_le_ofReal
    (cube (g.vel _) (g.vel _) pd (abs_nonneg _) (g.vel _) w (by positivity)
      (by unfold leftover;positivity) (fixed_nn g B L (Fintype.card V)) (ranks g e) v))

end
end CoulombR12.ShortLag
