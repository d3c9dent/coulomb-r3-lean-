import CoulombR12.WindowPayment.Part

/-! Bound the remaining internal product, keeping the negative logarithm of the neighbor. A distinct heavy edge gives the exact extra saving. -/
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

include tr co hit pair caps ep left in
theorem remainder (alt : χ = 0 ∨ (a₀.cut = none ∧ w.ζ < χ ∧ Heavy F A a₀ χ hn hc e)) :
    MarkCost.rest F.base A a₀ l hn hc ≤
      power n (IntervalMarks.debt F A w hn hc f - χ) := by
  have g := IntervalEvent.debt tr caps ep hit pair
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rcases alt with rfl|⟨z,l₀,i,m,ne,v⟩
  · rw [sub_zero];exact MarkCost.rest_le tr co g l
  obtain ⟨j,h,b,d⟩ := Flight.alternate tr co z l₀ m ne v
  have li : -(4*w.α) ≤ χ := by linarith [w.ha,w.hz,w.p.hlam_pos]
  have c := (Real.rpow_le_rpow_of_exponent_le nn.le li).trans b
  rw [MarkCost.rest_eq tr co,left]
  apply ENNReal.ofReal_le_ofReal
  exact VelocityTest.sub_product nn (Flight.adjusted_pos tr)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨d,h⟩))
    ((Finset.erase_subset ..).trans Finset.inter_subset_right)
    (by rw [Finset.prod_singleton,Flight.no_gain tr caps j c];exact b) g

include tr hit plain in
theorem discount (adj : e.Adj f) :
    power n (IntervalMarks.debt F A w hn hc f) * ENNReal.ofReal (Dates.mass F.base A f) ≤
      power n (p.lamStar + Binned.extra w) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np := zero_lt_one.trans nn
  obtain ⟨eq,m⟩ := weight tr f plain
  have z := WindowTest.discount nn m (hit.low f adj) (by linarith [p.hlam_pos,p.hlamStar_lo])
  rw [IntervalMarks.debt,power_plus np,power_plus np,mul_right_comm]
  refine mul_le_mul_left ?_ _
  unfold power negContrib
  rw [eq,←ENNReal.ofReal_mul (Real.rpow_nonneg np.le _)]
  exact ENNReal.ofReal_le_ofReal z

end
end CoulombR12.WindowPayment
