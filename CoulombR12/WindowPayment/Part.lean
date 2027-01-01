import CoulombR12.IntervalDetails.Switch
import CoulombR12.IntervalDecision.Bound
import CoulombR12.AnglePayment.Target

/-! Extract the physical inverse of the distinguished ordinary edge from the actual corrected product. Keep the logarithm in the charge. -/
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

def debit (p : LocalTestParams) (e f : LocalEdge P) :=
  ENNReal.ofReal ((n:ℝ)^(10*p.chi) * charge e f p)

def logCost (n : ℕ) (A : Graph.Settings) := ENNReal.ofReal (A.A*Real.log n)

include tr in
lemma weight (e : LocalEdge P) (o : ¬Marks.marked F.base A.ψ e) :
    adjusted F A (labels hn hc) (name e) = Dates.mass F.base A e ∧
    0 < Dates.mass F.base A e := by
  have r : adjusted F A (labels hn hc) (name e) = Dates.mass F.base A e := by
    rw [adjusted,show labels hn hc (name e) = e from labels_inverse hn hc _,ite_eq_right o,
      Binned.own]; rfl
  exact ⟨r,(Flight.adjusted_pos tr (name e)).trans_eq r⟩

include reg in
lemma crude (p : LocalTestParams) (e f : LocalEdge P) :
    debit p e f ≤
      logCost n A * (power n (10*p.chi) * ENNReal.ofReal (Dates.mass F.base A f)) := by
  have g := IntervalDetails.crude reg e f p
  have l := Real.log_nonneg reg.jump.one
  rw [reg.size] at g l
  unfold debit logCost power
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ←ENNReal.ofReal_mul (mul_nonneg A.ap.le l)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left g
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (mul_left_comm ..))

include tr co left ml off in
theorem extract :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc =
      ENNReal.ofReal (Dates.mass F.base A e)⁻¹ * MarkCost.rest F.base A a₀ l hn hc := by
  rw [Flight.identity tr co,←Finset.mul_prod_erase _ _
    (show name e ∈ keptSet a₀ by
      rw [←left,keptSet,←Chords.inside_image]
      exact Finset.mem_image_of_mem _ ml),
    ENNReal.ofReal_mul (inv_nonneg.mpr (Flight.adjusted_pos tr _).le),
    (weight tr e off).1,MarkCost.rest_eq tr co,left]

end
end CoulombR12.WindowPayment
