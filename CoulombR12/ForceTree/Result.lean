import CoulombR12.ForceTree.History

/-! The hypotheses needed by the long and short path estimates hold on one admitting history. Both choices of comparison are uniform. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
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
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
variable (data : History F S r₁ u₀ Λ c d D m M₁ M K L l b J σ p hn hc x)
    (root : Root B (pulses b C n J match₀) σ p)

def Cut (l : Level) (N ε : ℝ) :=
  (l = full ∧ ε = error N) ∨ (l = reduced ∧ ε = Route.coarse N)

structure Result (B : GroupSystem n) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (U : Frame.Pulses b C n) (σ : V → Fin n) (p : V → RoughPin) (ε H : ℝ) : Prop where
  dyn : Outcome (b.change (U.forces p)) B σ p ε H
  valid : ∀ i, p i ∈ U.valid i
  scale : Scale b hn hc σ p U

include lim in
lemma Limits.cut (test : Cut l n ε) :
    Control l F r₁ u₀ n ∧ Fine l F r₁ M K L n ε := by
  rcases test with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lim.main
  exact lim.coarse

lemma Cut.bound (test : Cut l N ε) (nn : 1 ≤ N) : ε ≤ 1 := by
  rcases test with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num)
  exact Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num [Route.h₀])

include lim field data root in
theorem result (test : Cut l n ε) :
    Result B hn hc (pulses b C n J match₀) σ p ε (Primitive.cap F C) := by
  obtain ⟨d,z,h,t⟩ := data.stopped
  have q := lim.facts h data.start data.delta t
  obtain ⟨g,ok,s⟩ := measures (match₀:=match₀) h q data.layout data.measured data.pins
    lim.ready lim.length
  obtain ⟨t₀,time,begin₀⟩ := root.exact
  have w : Play l B F u₀ (b.change ((pulses b C n J match₀).forces p)) σ p C
      (driftFee L n) t₀ :=
    ⟨field,data.pins,force data.layout match₀ g,time,begin₀⟩
  obtain ⟨ac,fn⟩ := lim.cut test
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have step : driftFee L n ≤ L*price l n :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn
      (neg_le_neg l.max)) lim.fee
  have dn : 0 ≤ driftFee L n := mul_nonneg lim.fee (price_nn _)
  exact ⟨Primitive.accuracy h w (ac h data.start data.delta t) data.tracks dn
    data.start fn le_rfl step (zero_le_one.trans lim.large) (test.bound nn),ok,s⟩

end
end CoulombR12.ForceTree
