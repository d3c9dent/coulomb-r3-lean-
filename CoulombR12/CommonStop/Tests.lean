import CoulombR12.CommonStop.InitialSet

/-! The paper's rank, shell, repeat, interval, cycle, angular and launch events at the same stopping time. -/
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

/-- The equality is tested over the full range of ranks in the statement. -/
def equality (o : s.Obs X) (x : X) :=
  ∃ j ≤ s.w.R, Graph.rank (Initial.background F) s.A s.D s.Z o.hn
    (labels o.hn (o.hc x)) j (o.paths x).t₁ = (n:ℝ)^rankThreshold s.w.K s.w.δ j

lemma plain {o : s.Obs X} {x : X} (h : s.equality o x) : o.hit x := by
  obtain ⟨j,p,a⟩ := h
  exact .inl ⟨j,p,a.ge⟩

lemma velocity {o : s.Obs X} {x : X} (h : VelocityCost.Occurs o x) : o.hit x := by
  obtain ⟨e,f,adj,c⟩ := h
  refine .inr (.inl ⟨0,Finset.mem_range.mpr (by omega),.inl ⟨e,f,adj,?_⟩⟩)
  exact c.imp id Or.inr

lemma repeated {o : s.Obs X} {x : X} (h : RepeatCost.Event o x) : o.hit x := by
  obtain ⟨e,f,adj,c⟩ := h
  exact .inr (.inl ⟨0,Finset.mem_range.mpr (by omega),.inl ⟨e,f,adj,.inr (.inl c)⟩⟩)

lemma interval {o : s.Obs X} {x : X} (h : PhysicalCost.interval o (s.w.g+1) x) : o.hit x := by
  obtain ⟨i,p,h⟩ := h
  exact .inr (.inl ⟨i,p,.inr h⟩)

lemma cyclic {o : s.Obs X} {x : X} (h : o.cycle x) : o.hit x := .inr (.inr (.inl h))

lemma marks {o : s.Obs X} {x : X} (h : o.pair x) : o.hit x := .inr (.inr (.inr (.inl h)))

lemma launches {o : s.Obs X} {x : X} (h : o.launch x) : o.hit x := .inr (.inr (.inr (.inr h)))

end Study

end
end CoulombR12.CommonStop
