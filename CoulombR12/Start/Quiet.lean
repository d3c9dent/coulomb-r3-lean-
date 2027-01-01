import CoulombR12.Start.Rank
import CoulombR12.Start.Cycles
import CoulombR12.Monitor.NoLocal

/-! Time zero is strictly below all new thresholds. The cycle conclusion
is uniform in the quantiles and the interval limit in the cycle test. -/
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


structure InitialBounds (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (b : ℝ) (P : GroupSystem n) : Prop where
  launch : Launch F u P
  tests : ∀ (Λ : Finset ℝ) (e : LocalEdge P),
    ¬occurs (background F) u.Tbar u.A u.ψ u.ε Λ e 0
  local_tests : ¬Monitor.localHit r T u.Tbar u.A P 0
  cycle : ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (a' b' : ℝ), a' ≤ 1/100 → b ≤ b' →
    ∀ (q : Sym2 (Fin n) → ℝ → ℝ) (k : ℕ) (ε : ℝ),
      ¬Sync.Test (· ≤ ·) ⊤ q (Graph.sums (background F) u (Sync.labels hn hc) 0) k
        ((n:ℝ)^(-a')) ((n:ℝ)^b') ε
  ranks : ∀ (D Z : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    ¬Graph.cross r (background F) u D Z hn (Sync.labels hn hc) 0
  launch_test : ∀ (K : Set PhasePoint) (L d D : ℝ) (k : ℕ) (p : ℝ) (X : Curve),
    LaunchTest.test F.toDensity K L d D k p X 0 < LaunchTest.tolerance n

theorem quiet (H : Launch F r₀ P) (k : 2 ≤ Opening.rate*r₁.K)
    (hz : r₀.ζ ≤ Opening.rate) (bp : 0 < b)
    (x : Start.Outcome (original F.extended) r₁.p r₀.A b r₁.δ r₁.R (Start.snap P))
    (t : Reserve F r₀ r₁.R r₁.δ J (Start.snap P)) (all : ∀ i, Start.snap P i ∈ J) :
    InitialBounds F r₁ r₀ b P := by
  refine ⟨H,H.no_hit,Monitor.outset ⟨H.setup,H.count⟩ r₁ r₀.tp x,?_,
    rank_zero H x.good k hz t all,?_⟩
  · intro hn hc a' b' l g q m ε
    have p := (Start.barrier_range r₁.p bp).1
    have v : Start.heavy ≤ Start.barrier r₁.p b := by unfold Start.heavy; linarith
    exact cycle_zero (H.exact_values hn hc) H.only x.good t.nl.le v l
      ((min_le_left _ _).trans g) ⊤ q m ε
  · intro K L d D m p X
    rw [LaunchTest.initial,LaunchTest.tolerance]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans t.nl) _
end
end CoulombR12.Initial
