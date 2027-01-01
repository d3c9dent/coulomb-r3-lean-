import CoulombR12.Short.Root

/-! Integrate the conditional bounds on the root fibers without introducing a measurable choice of histories. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}
variable {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}

def fiber (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (Z₀ : Set ((V → RoughPin) × PhasePoint)) (z : PhasePoint) :=
  {p | (p,toAnchor U anchor p z) ∈ Z₀}

lemma integrate (ma : Measurable anchor) (mE : MeasurableSet Z₀)
    (mb : MeasurableSet V₀)
    (region : ∀ p z, (p,z) ∈ Z₀ → toZero U anchor p z ∈ V₀)
    {A : ℝ≥0∞} (h : ∀ z ∈ V₀, MeasurableSet (fiber U anchor Z₀ z) →
      Measure.pi ν (fiber U anchor Z₀ z) ≤ A) :
    ((Measure.pi ν).prod volume) Z₀ ≤ volume V₀ * A := by
  let g := fun a : (V → RoughPin) × PhasePoint => (a.1,toAnchor U anchor a.1 a.2)
  have mp := anchor_change U ν ma
  have me : MeasurableSet (g ⁻¹' Z₀) := mp.measurable mE
  rw [←mp.measure_preimage mE.nullMeasurableSet,Measure.prod_apply_symm me]
  calc
    _ ≤ ∫⁻ z, V₀.indicator (fun _ => A) z ∂volume := by
      apply lintegral_mono
      intro z
      change Measure.pi ν (fiber U anchor Z₀ z) ≤ _
      by_cases t : z ∈ V₀
      · rw [indicator_of_mem t]
        exact h z t (measurable_prodMk_right me)
      have r : fiber U anchor Z₀ z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p u => t ?_
        have e := region p (toAnchor U anchor p z) u
        rwa [invert] at e
      rw [r,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator mb,setLIntegral_const,mul_comm]

end
end CoulombR12.Short
