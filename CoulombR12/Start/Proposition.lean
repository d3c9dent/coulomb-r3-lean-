import CoulombR12.Returns.Selected
import CoulombR12.Start.Quiet

/-! Proposition p:start on a normalized interval. The mass and return
conditions suffice here. Elasticity is not used in the initial event. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}

open CoulombR12.Opening
variable {w₀ : Sym2 (Fin n) → ℝ} {h₃ : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J₀ : Finset (Sym2 (Fin n))} {b₀ σ : ℝ}

variable {r₁ : Coordinates.Range} {δ : ℝ}

def limits (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings) : Prop :=
  fineMark u.ψ ∧ exponent F u.ψ < ud ∧ 2 ≤ Opening.rate*r.K ∧ u.ζ ≤ Opening.rate

def clean (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings) (b : ℝ)
    (y : State n) := ∀ (P : GroupSystem n) (s : ℝ), Strong.IsOrbit F.extended y s P →
      InitialBounds F r u b P

theorem initial_event (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended))
    (p : limits F r u) (bp : 0 < b) : High F.extended (fun _ => clean F r u b) := by
  obtain ⟨c,cp,buf⟩ := ready_layers F S
  obtain ⟨U,t,v⟩ := regions F S h cp buf
  have l := launch_law F u p.1 h S cp buf U t v
  have z := usual F.extended r.p u.ap bp r.hd (r.hd'.trans r.hu) r.R
  have w := reserve_law F u r.R p.1 p.2.1 r.hd S c U t
  refine (l.both (z.both (w.both v))).mono ?_
  exact Eventually.of_forall fun n y x P s o => by
    have e : Start.snap P = y := o.input
    have f := x.2
    rw [← e] at f
    exact quiet (x.1 P s o) p.2.2.1 p.2.2.2 bp f.1 f.2.1 f.2.2

def threshold_of (F : FlowData a T) (W : Weights)
    (mass0 : massCondition W (phaseDensity (F.f 0))) : Threshold W (law F.extended) := by
  apply threshold
  rw [law,initial_eq]; exact mass0

theorem proposition_start (F : FlowData a T) (r : Coordinates.Range)
    (u : Graph.Settings) (hw : Admissible W F.toDensity) (p : limits F r u)
    (bp : 0 < b) : High F.extended (fun _ => clean F r u b) :=
  initial_event F r u hw.returns (threshold_of F W hw.mass) p bp
end
end CoulombR12.Initial
