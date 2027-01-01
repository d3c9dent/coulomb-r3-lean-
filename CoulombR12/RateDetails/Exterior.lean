import CoulombR12.SeedDetails.Allowance
import CoulombR12.PaperPowers.Later
import CoulombR12.Strong.Full

/-! The exterior-rank saving for the actual restored bridge count. Both inequalities use the previously fixed early and late parameters. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Sync CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section3.FirstEquality
open CoulombR12.Rates CoulombR12.Strong
open Passages.Graph
open CoulombR3.Section4.Rates (Pair edgeConst singleton_mass twice_pairs)
variable {n k : ℕ} {D Z ε η γ d c C τ : ℝ} {B : IntervalBackground} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
set_option linter.unusedSectionVars false

open PaperPowers
open CoulombR12.Tree (d₀)
open Diagonal Coordinates Reduction.Blocks Coordinates.Replay
open TreeVolume (bridges)
open Specification (insideCost)
variable {J₀ : ℕ} {b d₂ ψ e : ℝ} {H : Full n}

theorem net (a₀ : Specification.Route r H) (h : Earlier r J₀ ψ e)
    (t : Later r b τ η ε γ d₂ e) (p : 0 ≤ d) (a : d ≤ 2*r.p.lam) :
    ε+τ+(r.α+r.ζ)*Seeds.extra a₀+
        12*d*((bridges a₀.q:ℝ)-insideCost a₀.q a₀.J) -
        (if 0 < Seeds.extra a₀ then d₀/2 else 0)-10*τ ≤ ε-9*τ ∧ ε-9*τ < 0 := by
  have q := (costsmall h).1
  have nn : 0 ≤ r.α+r.ζ := by rw [h.zeta];positivity [h.alpha.pos,h.weight.pos]
  have price : (r.α+r.ζ)*r.g + 12*d*r.g < d₀/4 := by
    have f := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) r.g)
    linarith only [q,f,Tree.pos]
  have k := SeedDetails.net a₀ p nn price ε τ
  constructor <;> linarith only [k,t.pos,t.small,t.ep]

end
end CoulombR12.RateDetails
