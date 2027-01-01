import CoulombR12.CommonStop.Probability

/-! Discharge the uniform panels and all fixed cost inequalities in the specified occurrence estimate. -/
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

/-- Proposition p:seedprob in the common setup. The only event-specific
input is the specification, with its weighted cover, admissible transfer of
times and local majorants. These may depend on n. The constant is independent
of the specifications, the observation and the event. -/
def SeedAt (v : ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∀ (t C K : ℝ), 0 < t → 0 < C → 0 ≤ K → ∀ (l j : ℕ),
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} (o : s.Obs X),
    X ⊆ s.domain n → ∀ U : Set (State n),
    Seeds.Suffices o s.cal s.d M s.ε t v s.η s.k s.b C K l j U →
    samples F.extended (Fin n) U ≤ ENNReal.ofReal (B * (n:ℝ)^(-9*t+s.ε))

theorem at_loss (inp : Seeds.Inputs F s.w s.cal s.A s.Λ s.d s.ε s.D s.Z s.β v s.η s.k s.b)
    (vp : 0 < v) (afford : Seeds.affordable s.w v) : s.SeedAt v := by
  filter_upwards [Seeds.panels inp s.par s.safe s.ranked] with M p t C K tp cp kp l j
  obtain ⟨C₀,f⟩ := p.exists
  obtain ⟨B,b,h⟩ := Seeds.proposition_seedprob F s.S s.w s.cal s.A s.Λ s.β s.d M s.ε
    s.D s.Z s.c s.d₁ s.D₁ 1 C₀ 1 s.η s.k s.b s.m s.r s.M₀
    vp afford tp cp kp l j
  refine ⟨B,b,?_⟩
  filter_upwards [f,h] with n p q X o sub U u
  exact q o (p o (fun _ z => (s.good (sub z)).2)) U u

def SeedBound : Prop :=
  s.SeedAt s.v ∧ ∀ {d' : ℝ}, Scales.maximum s.w ≤ d' → d' ≤ 2*s.w.p.lam → s.SeedAt d'

theorem proposition_seedprob : s.SeedBound := by
  refine ⟨s.at_loss s.inp s.terms.pair.vp s.terms.cheap,?_⟩
  intro d' lo hi
  have pos := (Scales.bounds s.w 0 0).1.trans (Scales.bounds s.w 0 0).2.1
  obtain ⟨p,c⟩ := s.vary lo hi
  exact s.at_loss p (pos.trans_le lo) c

theorem both_choices : s.SeedAt (Scales.maximum s.w) ∧ s.SeedAt (2*s.w.p.lam) :=
  ⟨s.proposition_seedprob.2 le_rfl s.limits,s.proposition_seedprob.2 s.limits le_rfl⟩

theorem seed_decay :
    ∀ᶠ M : ℝ in atTop, ∀ (C K : ℝ), 0 < C → 0 ≤ K → ∀ (l j : ℕ),
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal (B * (n:ℝ)^(-9*s.θ+s.ε))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} (o : s.Obs X),
      X ⊆ s.domain n → ∀ U : Set (State n),
      Seeds.Suffices o s.cal s.d M s.ε s.θ s.v s.η s.k s.b C K l j U →
      samples F.extended (Fin n) U ≤ ENNReal.ofReal (B * (n:ℝ)^(-9*s.θ+s.ε)) := by
  have c := s.proposition_seedprob.1
  unfold SeedAt at c
  filter_upwards [c] with M f C K cp kp l j
  obtain ⟨B,b,h⟩ := f s.θ C K s.terms.pair.tp cp kp l j
  refine ⟨B,b,?_,h⟩
  rw [show -9*s.θ+s.ε = -(9*s.θ-s.ε) by ring]
  exact (Decay.power b.le (sub_pos.mpr s.terms.slack)).limit

end Study

end
end CoulombR12.CommonStop
