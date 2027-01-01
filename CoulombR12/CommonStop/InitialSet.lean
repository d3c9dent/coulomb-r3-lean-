import CoulombR12.CommonStop.Calibration

/-! A single Borel initial set and a first occurrence on every sample size at least three. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CommonStop
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Admissible returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
open Hierarchy (Coarse Fine mu)
open CoulombR3.Section4.Rates (below linear rank_cap rank_gaps coarseRank lastRank positive)
variable {ψ lam : ℝ} {K G : ℕ}
set_option maxRecDepth 4096
open Assembly (Terms)
open CoulombR3.Section3.Stop (Decay)
open CoulombR3.Section4.Marginal (Free)

namespace Study
variable (s : Study F W e) {X : Set (State n)}

def initial (n : ℕ) (y : State n) :=
  Monitor.Entry F s.w s.A s.β y ∧ launch F s.S s.G s.J n y

def domain (n : ℕ) := High.domain F.extended s.initial n

theorem high : High F.extended s.initial := s.start.both s.extra

lemma measurable (n : ℕ) : MeasurableSet (s.domain n) := High.dom_meas

lemma good {y : State n} (h : y ∈ s.domain n) :
    Monitor.Entry F s.w s.A s.β y ∧ launch F s.S s.G s.J n y := High.valid h

lemma loss : Decay (fun n => samples F.extended (Fin n) (s.domain n)ᶜ) := s.high.full

abbrev watch (n : ℕ) := monitor F s.S s.c s.d₁ s.D₁ s.m n

abbrev Obs (X : Set (State n)) :=
  Observation F s.w s.A s.D s.Z s.Λ (s.watch n) s.β X

lemma observer (hn : 3 ≤ n) : Nonempty (s.Obs (s.domain n)) :=
  Monitor.observe (s.measurable n) (fun x => (s.good x.property).1) (s.par.valid n)
    (s.inp.std.len ▸ F.haT) s.inp.std.tests.floor hn s.D s.Z s.Λ

theorem costs_bound :
    ∃ f : ℕ → ℝ≥0∞, Decay f ∧ ∀ᶠ n in atTop, ∀ {X : Set (State n)}
      (o : s.Obs X), X ⊆ s.domain n → samples F.extended (Fin n) o.event ≤ f n := by
  obtain ⟨f,p,h⟩ := s.costs.hit s.inp.std.delta s.inp.std.term
  refine ⟨f,p,?_⟩
  filter_upwards [h] with n c X o sub
  exact c o fun _ y => (s.good (sub y)).2

end Study

end
end CoulombR12.CommonStop
