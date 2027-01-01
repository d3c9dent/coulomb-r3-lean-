import CoulombR12.WindowPayment.Raised

/-! If the neighbor is removed, its weight is saved, without a λ-star loss. The alternative distinct-heavy case pays the common minimum. -/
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

include tr reg co hit left ml off ep caps pair in
theorem removed (drop : Spread.removed a₀ = some (name f))
    (weak : Dates.mass F.base A f ≤ (n:ℝ)^(-ρ)) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * debit p e f ≤
      tariff A (Dates.mass F.base A e) n (10*p.chi + TwoWeights.loss w - ρ) := by
  have g := IntervalDecision.erase tr hit ep caps pair co drop l
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [extract tr left ml off co,tariff,mul_assoc]
  have h : debit p e f ≤ logCost n A * (power n (10*p.chi)*power n (-ρ)) :=
    (crude reg p e f).trans (mul_le_mul_right (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal weak) _) _)
  refine mul_le_mul_right ((mul_le_mul' g h).trans ?_) _
  rw [mul_left_comm,←power_plus np,←power_plus np]
  exact mul_le_mul_right (power_le nn (by linarith only [extra_le w])) _

include tr reg co hit left ml off plain ep caps pair in
theorem quick (strong : w.ζ < μ₁)
    (alt : (Spread.removed a₀ = some (name f) ∧ Dates.mass F.base A f < (n:ℝ)^(-Fan.α₀)) ∨
      (a₀.cut = none ∧ Heavy F A a₀ μ₁ hn hc e)) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * debit p e f ≤
      tariff A (Dates.mass F.base A e) n
        (10*p.chi + p.lamStar + TwoWeights.loss w - min Fan.α₀ μ₁) := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rcases alt with ⟨r,y⟩|⟨r,y⟩
  · refine (removed tr reg hit left ml off ep caps pair co r y.le).trans ?_
    apply mul_le_mul_right
    apply mul_le_mul_right
    exact power_le nn (by linarith only [min_le_left Fan.α₀ μ₁,p.hlam_pos,p.hlamStar_lo])
  refine (raised tr reg hit left ml off plain ep caps pair co (.inr ⟨r,strong,y⟩)).trans ?_
  apply mul_le_mul_right
  apply mul_le_mul_right
  exact power_le nn (by linarith only [min_le_right Fan.α₀ μ₁])

end
end CoulombR12.WindowPayment
