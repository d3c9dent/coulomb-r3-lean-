import CoulombR12.PhysicalCost.Union

/-! The original five physical local tests incur a single vanishing charge on the arbitrary classical interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.returnCondition W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    (trees : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z (lim w.g k η) n)
    (ls : IntervalEvent.Listed w Λ) (dp : 0 < D)

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (θ v η τ d : ℝ) : Prop where
  shell : VelocityCost.Terms w A θ v η τ w.p.rho (w.p.sigma/2)
  point : VelocityCost.Terms w A θ v η τ w.p.rhoStar w.p.lamStar
  again : RepeatCost.Terms w A θ v η τ d
  intervals : ∀ i ≤ w.g+1, IntervalCost.Terms w A (Scales.params w i) θ v η τ d

include par inp hw safe ranked cheap slack trees ls dp in
theorem physical (t : Terms w A θ v η τ d) :
    Charge F w A D Z Λ (monitor F S c d₁ D₁ m) β (launch F S G₂ J₅) Observation.physical := by
  have p := VelocityCost.proposition_velocitytests par inp hw safe ranked cheap slack t.shell t.point
  have q := RepeatCost.proposition_repeatloc par inp hw t.again safe ranked cheap slack trees
  have z := all_levels (j:=w.g+1) (fun i hi =>
    IntervalChord.proposition_interval par inp hw safe ranked cheap slack hi ls dp (t.intervals i hi))
  exact sub ((p.add q).add z) split

end
end CoulombR12.PhysicalCost
