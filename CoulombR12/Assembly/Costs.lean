import CoulombR12.Returns.Selected
import CoulombR12.CycleCost.Theorem
import CoulombR12.PhysicalCost.Theorem
import CoulombR12.LaunchCost.Launch
import CoulombR12.Budget.Plain

/-! Combine the five probability bounds on one common stopping experiment. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Assembly
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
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
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (θ v η τ d ε : ℝ) (k r M₀ : ℕ) : Prop where
  plain : Budget.Conditions w v r M₀
  cheap : Seeds.affordable w v
  slack : ε < 9*θ
  ls : IntervalEvent.Listed w Λ
  physical : PhysicalCost.Terms w A θ v η τ d
  launch : LaunchCost.Terms w A θ v η k
  pair : PairCost.Terms w A Λ θ v η τ d
  cycle : CycleLarge.Policy w θ v η τ
  small : w.α ≤ A.ψ/20
  gamma : w.γ < τ/2

variable (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Admissible W F.toDensity)
    (short : a ≤ Local.localTime F.toDensity.M/4)
    (ranked : Ranks.Enough r)
    (dp : 0 < D)
    (trees : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z (lim w.g k η) n)
    (t : Terms w A Λ θ v η τ d ε k r M₀)
    (bs : 1 ≤ b) (full : lim w.g k η ≤ b)

include par inp hw short ranked dp trees t bs full in
theorem costs (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n)) :
    Monitor.Costs F w A D Z Λ (monitor F S c d₁ D₁ m) β (launch F S G₂ J₅) := by
  refine ⟨Budget.proposition_plain inp.std par inp.prep safe ranked t.plain,?_,?_,?_,?_⟩
  · exact PhysicalCost.physical par inp hw.returns safe ranked t.cheap t.slack trees t.ls dp t.physical
  · exact CycleCost.proposition_cycletests par inp hw safe ranked t.cheap t.slack dp t.pair full
      t.cycle t.small t.gamma short
  · exact PairCost.proposition_pairtests par inp hw safe ranked t.cheap t.slack dp t.pair bs
  exact LaunchCost.launch_occ par inp hw.returns t.launch safe trees ranked t.cheap t.pair.tp t.slack

include par inp hw short ranked dp trees t bs full in
theorem rates (p : Initial.limits F w A) (q : High F.extended (fun _ =>
    Initial.tested F.extended w.β w.γ w.c)) (hd : w.δ < e) (hg : 4*w.γ < e) :
    Rates.Proposition F e := by
  obtain ⟨J,s,h⟩ := Measured.iid F hw
  exact Monitor.strong (costs par inp hw short ranked dp trees t bs full
    (s.mono fun n z => z.1)) hw p inp.std.tests.pos inp.std.tests.floor q
    (Budget.high_launch par h) (Eventually.of_forall par.valid) (inp.std.len ▸ F.haT)
    dp inp.std.delta hd hg inp.std.term

end
end CoulombR12.Assembly
