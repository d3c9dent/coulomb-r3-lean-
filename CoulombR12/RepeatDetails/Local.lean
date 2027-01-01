import CoulombR12.RepeatDetails.Charge
import CoulombR12.Returns.Later

/-! The actual velocity measure of the local-lag hit times the tree cost, with strict and non-strict endpoints handled by inclusion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RepeatDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)

open TreeVolume (here)
open VelocityTest (on_interval)
open PinMoment (pin)
variable {N R : ℝ}

theorem local_hit {B₀ : RoughSpatialField} {m₀ l c : ℝ} {G : PhasePoint → PhasePoint}
    (small : |m₀-s| ≤ Local.localTime B₀.lip)
    (hc : 0 ≤ c) (hcG : (Local.gron B₀ a T)^2*c ≤ 7/15)
    (h : PhaseChain B₀ (-a) T true s m₀ l G)
    (hs : s ∈ Icc (-a) T) (hm : m₀ ∈ Icc (-a) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-a) T)) (z : PhasePoint) (x₀ : R3)
    {μ : Measure R3} (hA : 0 ≤ C)
    (hμ : ∀ u : R3, ∀ r : ℝ, 0 ≤ r → μ (closedBall u r) ≤ ENNReal.ofReal (C*r^2))
    {S₀ : Set R3} {I : Set ℝ} {Z₀ : ℝ → R3} {V : ℝ}
    (hv : 0 ≤ V) (hi : I ⊆ Icc (-a) T) (hr : ∀ t ∈ I, Local.Route B₀ c s m₀ t)
    (w : Coordinates.Range) (lp : 0 < L) :
    let X₁ := fun u t => ((B₀.flow hm hg).atPhase (G (x₀,u) + z) t).1
    (∀ u ∈ S₀, ∀ t ∈ I, ∀ r ∈ I, ‖X₁ u t - X₁ u r‖ ≤ V * |t-r|) →
    (∀ t ∈ I, ∀ r ∈ I, ‖Z₀ t - Z₀ r‖ ≤ V * |t-r|) →
    ∀ᶠ n : ℕ in atTop, ∀ U ≤ RepeatTree.price w n,
      U * μ {u | u ∈ S₀ ∧ ∃ t ∈ I, VelocityTest.lag n ≤ |t-s| ∧
        ‖X₁ u t - Z₀ t‖ ≤ L*TreeVolume.allowance n} ≤
        ENNReal.ofReal ((8*C*((2+2*V)/((7/15)/(1+c)))^2)*L*(n:ℝ)^(expTree w-7/100:ℝ)) := by
  intro X₁ f₁ f₂
  filter_upwards [fits L,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1]
    with n fee nn U bound
  exact paid w nn bound (Local.hitcost small hc hcG h hs hm hg z x₀ hA hμ
    (mul_pos lp (TreeVolume.allowance_pos (zero_lt_one.trans_le nn))) fee hv hi hr f₁ f₂)

end
end CoulombR12.RepeatDetails
