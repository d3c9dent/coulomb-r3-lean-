import CoulombR12.CommonStop.MarginalEvents

/-! Simultaneous polynomial tail and small-o conclusions for the stopping probability propositions. -/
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

/-- Bounds are expressed in the unconditioned product law. In addition to
the cost of any first occurrence we include the discarded initial samples.
The constant and exponent are common to all tests and all observations. -/
def Conclusions : Prop :=
  (∀ n, MeasurableSet (s.domain n)) ∧
  (∀ n, 3 ≤ n → Nonempty (s.Obs (s.domain n))) ∧
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal (C*(n:ℝ)^(-c))) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} (o : s.Obs X), X ⊆ s.domain n →
      samples F.extended (Fin n) (s.domain n)ᶜ + samples F.extended (Fin n) o.event ≤
        ENNReal.ofReal (C*(n:ℝ)^(-c)) ∧ s.Paid o (ENNReal.ofReal (C*(n:ℝ)^(-c)))

theorem conclusions : s.Conclusions := by
  obtain ⟨f,cost,bound⟩ := s.costs_bound
  obtain ⟨C,c,cp,cc,h⟩ := s.loss.add cost
  refine ⟨s.measurable,fun _ => s.observer,C,c,cp,cc,(Decay.power cp cc).limit,?_⟩
  filter_upwards [bound,h] with n u k X o sub
  have v := (add_le_add le_rfl (u o sub)).trans k
  exact ⟨v,s.paid o ((le_add_self).trans v)⟩

/-- The complement of the common event keeps the original trajectories
through the full interval. -/
theorem success (o : s.Obs (s.domain n)) (x : s.domain n) (hx : x.val ∉ o.event) :
    Strong.complete F.extended s.w s.A s.D s.Z s.Λ x.val :=
  o.done x hx

end Study

end
end CoulombR12.CommonStop
