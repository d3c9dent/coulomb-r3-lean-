import CoulombR12.Short.Decision
import CoulombR3.Section2.RoughPulseMeasurable

/-! Reset the measured root along the chosen forced trajectory. The anchor can depend on the pins. All claims are for the original phase volume. -/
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

def toAnchor (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) :=
  (b.B.flow b.reg.origin ((U.forces p).integrable b.root)).atPhase z (anchor p)

def toZero (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) :=
  (b.B.flow (anchor p).property ((U.forces p).integrable b.root)).atPhase z 0

lemma invert (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) : toZero U anchor p (toAnchor U anchor p z) = z := by
  unfold toZero toAnchor
  rw [b.B.flow_restart b.reg.origin (anchor p).property b.reg.origin,
    (b.B.flow b.reg.origin _).initial b.reg.origin]

lemma inject (U : Frame.Pulses b C n) (anchor : (V → RoughPin) → Icc (-a) T)
    (p : V → RoughPin) (z : PhasePoint) : toAnchor U anchor p (toZero U anchor p z) = z := by
  unfold toZero toAnchor
  rw [b.B.flow_restart (anchor p).property b.reg.origin (anchor p).property,
    (b.B.flow (anchor p).property _).initial (anchor p).property]

theorem anchor_change (U : Frame.Pulses b C n) (ν : V → Measure RoughPin)
    [∀ i, IsFiniteMeasure (ν i)] (ma : Measurable anchor) :
    MeasurePreserving
      (fun a : (V → RoughPin) × PhasePoint => (a.1,toAnchor U anchor a.1 a.2))
      ((Measure.pi ν).prod volume) ((Measure.pi ν).prod volume) := by
  refine (MeasurePreserving.id (Measure.pi ν)).skew_product (g:=toAnchor U anchor)
    ?_ (Eventually.of_forall fun p => ?_)
  · have h := (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).2.1 b.root
    have j : Measurable fun x : ((V → RoughPin) × PhasePoint) × ℝ =>
        (U.forces x.1.1).force b.root x.2 := h.comp (measurable_fst.fst.prodMk measurable_snd)
    exact b.B.pulse_flow_measurable
      (g:=fun x : (V → RoughPin) × PhasePoint => (U.forces x.1).force b.root)
      j (fun x => (U.forces x.1).integrable b.root) measurable_const
      (measurable_subtypeVal.comp (ma.comp measurable_fst))
      (fun _ => b.reg.origin) (fun x => (anchor x.1).property) measurable_snd
  exact (b.B.flow_measurePreserving b.reg.origin (anchor p).property
    ((U.forces p).integrable b.root) b.reg.sym).map_eq

end
end CoulombR12.Short
