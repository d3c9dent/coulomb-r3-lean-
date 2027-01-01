import CoulombR12.CommonStop.Specification

/-! One first-occurrence estimate on the original product space for the entire family of tests. -/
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

/-- Propositions p:plain, p:velocitytests, p:repeatloc, p:interval, p:cycles
and the restricted cycle probabilities, at once. This is also the setting
in which p:seedprob holds. The time shortened here is the artificial
negative-time extension only. -/
theorem simultaneous (F : FlowData a σ) (hw : Admissible W F.toDensity) (ep : 0 < e) :
    ∃ (b : ℝ) (G : FlowData b σ), G.toDensity = F.toDensity ∧ b ≤ a ∧
      ∃ s : Study G W e, s.Conclusions ∧ s.SeedBound := by
  let b := min a (Local.localTime F.toDensity.M/4)
  have bp : 0 < b := lt_min F.ha (by positivity [Local.localTime_pos F.toDensity.m_nonneg])
  let G : FlowData b σ := ⟨F.toDensity,bp,(min_le_left ..).trans F.haT,F.hT⟩
  obtain ⟨s⟩ := exists_study G hw (min_le_right ..) ep
  exact ⟨b,G,rfl,min_le_left ..,s,s.conclusions,s.proposition_seedprob⟩

/-- In particular any sequence of events covered by the first tests is
small under the original product probability. A sample outside the initial
set is permitted in this formulation. -/
theorem covered (s : Study F W e) (U : ∀ n, Set (State n))
    (h : ∀ᶠ n in atTop, ∀ o : s.Obs (s.domain n),
      ∀ x : s.domain n, x.val ∈ U n → o.hit x) :
    Decay (fun n => samples F.extended (Fin n) (U n)) ∧
    Tendsto (fun n => samples F.extended (Fin n) (U n)) atTop (𝓝 0) := by
  obtain ⟨_,_,C,c,p,r,_,fee⟩ := s.conclusions
  have b : Decay (fun n => samples F.extended (Fin n) (U n)) := by
    refine ⟨C,c,p,r,?_⟩
    filter_upwards [h,fee,eventually_ge_atTop 3] with n use cost hn
    obtain ⟨o⟩ := s.observer hn
    have sub : U n ⊆ (s.domain n)ᶜ ∪ o.event := by
      intro x e
      by_cases x₀ : x ∈ s.domain n
      · exact .inr ⟨⟨x,x₀⟩,use o ⟨x,x₀⟩ e,rfl⟩
      exact .inl x₀
    exact (measure_mono sub).trans ((measure_union_le ..).trans (cost o le_rfl).1)
  exact ⟨b,b.limit⟩

end
end CoulombR12.CommonStop
