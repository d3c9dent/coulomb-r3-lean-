import CoulombR12.Short.Thresholds
import CoulombR3.Section3.KickPrediction

/-! Use the actual oriented, signed Kepler force on each retained edge. Its extension at nonpositive times, the radius and all the single-pin estimates agree with ATG. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rays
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
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}

def Matching (J : SimpleGraph V) := ∀ {i j k}, J.Adj i j → J.Adj i k → j = k

def pulses (b : Frame V a T) (C N : ℝ) (J : SimpleGraph V) (j : Matching J) :
    Frame.Pulses b C N where
  H := J
  matching := j
  F := fun _ => Kick.force N T
  int := fun _ e => (Kick.force_int N T e).integrableOn
  meas := fun _ => Kick.force_m N T
  valid := fun i => {p | (∃ v, roughChild b.G b.tree b.root J v i) →
    p ∈ Kick.admitted N a T C}
  Q := fun _ => Kick.speed N
  hard := fun i _ h p hp => by
    obtain ⟨_,l,k,_⟩ := hp ⟨i,h⟩
    exact ⟨l,Kick.speed_le _ _,k⟩
  kick := fun i _ h p hp m z hz => by
    obtain ⟨x,y,w⟩ := (hp ⟨i,h⟩).2.2.2 m
    exact ⟨x,by rcases hz with rfl|rfl; exact y; exact w⟩
  rot := fun _ _ _ g e _ _ t => Kick.equiv g N T e t

lemma valid {j : Matching J} (i : V) :
    MeasurableSet ((pulses b C N J j).valid i) := by
  by_cases m : ∃ v, roughChild b.G b.tree b.root J v i
  · exact (show (pulses b C N J j).valid i = Kick.admitted N a T C by
      ext f; exact ⟨fun h => h m,fun h _ => h⟩) ▸ Kick.admitted_m N a T C
  have u : (pulses b C N J j).valid i = univ := eq_univ_of_forall fun _ h => (m h).elim
  exact u.symm ▸ MeasurableSet.univ

end
end CoulombR12.Rays
