import CoulombR12.ShortLag.Fixed

/-! Localization of ATG LagScaled to times separated by at most the local flow time. -/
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

include g d₁ hr ok in
lemma scaled (data : ShortTwo.Preserves B L)
    (short : ∀ x y, |τ x-τ y| ≤ Local.localTime L.lip)
    (maxi : ∀ i, q i ≤ Q) (top : ∃ i, q i = Q) :
    phaseMass B L c C R p q τ ≤
      ENNReal.ofReal (fixedConst B L C R (Fintype.card V) * (∏ k, (q k)^2) /
        (Q^3 * (weighted c q τ i)^3)) := by
  have qp := (g.vel i).trans_le (maxi _)
  have a : 0 ≤ firstPrice c C p τ i :=
    content_nn (mul_pos g.cp (g.pos _)).le
      (div_nonneg (mul_nonneg (by norm_num) (mul_pos g.cp (g.pos _)).le) d₁.le)
  have u : 0 ≤ (width c q i / Q)^3 :=
    pow_nonneg (div_nonneg ((g.vel i).le.trans (le_max_left ..)) qp.le) _
  have v (k : V) (_ : k ∈ c.trail i) : 0 ≤ rate B L C p q k :=
    content_nn (mul_pos g.cp (g.pos _)).le (wide_pos g _ _ _).le
  have l := mul_nonneg a u
  rw [←scale_eq g d₁ qp,ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => (norm_pos g j).le)),
    ENNReal.ofReal_mul (mul_nonneg l (content_nn hr hr)),ENNReal.ofReal_mul l,
    ENNReal.ofReal_mul a,ENNReal.ofReal_prod_of_nonneg v]
  exact mul_le_mul' le_rfl (fixed_volume g hr ok d₁ data short maxi top)

end
end CoulombR12.ShortLag
