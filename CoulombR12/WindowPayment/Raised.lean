import CoulombR12.WindowPayment.Save

/-! Exact interval exponent before pin integration. The exceptional neighbor is paid only once and the logarithm remains explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowPayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Reduction
open TreeVolume (Ed label)
open FirstEquality (power power_plus power_le)
open Seeds (Compatible internal graphOf)
open VelocityTest (name keptSet)
open Flight (adjusted)
open IntervalEvent (Hit Duo)
open IntervalTail (Costs span)
open IntervalDetails (charge)
open IntervalDecision (Heavy)
open CoulombR12.Tree (μ₁)
open CoulombR3.Section4.Marginal (Free)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {n k : ℕ} {a σ D Z d M C ε N β χ ρ δ τ v Q G q R : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {H : Full n} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {F : FlowData a σ}
    {cal : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {η : ℝ} {I₀ : Full n} {a₀ : Specification.Route w H}
    {l : Ed a₀.q} {s₁ s₂ : ℝ} {e f : LocalEdge P} {p : LocalTestParams}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal A w.p Λ d M P)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p P.N)
    (left : label a₀.q l = name e) (ml : l ∈ internal a₀)
    (off : ¬Marks.marked F.base A.ψ e)
    (plain : ¬Marks.marked F.base A.ψ f)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀)

lemma extra_le (w : Coordinates.Range) : Binned.extra w ≤ TwoWeights.loss w :=
  (le_add_of_nonneg_left w.ha.le).trans (TwoWeights.allowance w)

def tariff (A : Graph.Settings) (m : ℝ) (n : ℕ) (y : ℝ) :=
  ENNReal.ofReal m⁻¹ * (logCost n A * power n y)

include tr reg co hit left ml off plain ep caps pair in
theorem raised (alt : χ = 0 ∨ (a₀.cut = none ∧ w.ζ < χ ∧ Heavy F A a₀ χ hn hc e)) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * debit p e f ≤
      tariff A (Dates.mass F.base A e) n (10*p.chi + p.lamStar + TwoWeights.loss w - χ) := by
  have rem := remainder tr hit left ep caps pair co alt
  have pay := discount tr hit plain pair.adj
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [extract tr left ml off co,tariff,mul_assoc]
  refine mul_le_mul_right ((mul_le_mul' rem (crude reg p e f)).trans ?_) _
  rw [sub_eq_add_neg,power_plus np]
  let z := power n (IntervalMarks.debt F A w hn hc f)
  let m := ENNReal.ofReal (Dates.mass F.base A f)
  calc
    _ = logCost n A * ((power n (10*p.chi) * power n (-χ)) * (z*m)) := by
      unfold z m
      ac_rfl
    _ ≤ logCost n A * ((power n (10*p.chi) * power n (-χ)) *
        power n (p.lamStar + Binned.extra w)) := mul_le_mul_right (mul_le_mul_right pay _) _
    _ ≤ _ := by
      rw [←power_plus np,←power_plus np]
      exact mul_le_mul_right (power_le nn (by linarith only [extra_le w])) _

include tr reg co hit left ml off plain ep caps pair in
theorem cyclic :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * debit p e f ≤
      tariff A (Dates.mass F.base A e) n (10*p.chi + p.lamStar + TwoWeights.loss w) := by
  simpa only [sub_zero] using raised tr reg hit left ml off plain ep caps pair co (χ:=0) (.inl rfl)

end
end CoulombR12.WindowPayment
