import CoulombR12.Restore.Theorem
import CoulombR12.FixedCoordinates.Theorem

/-! The bulk bounds used for restoring a bridge follow from the prefix itself, without a terminal test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.BridgeEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}
open Restore
open FixedCoordinates (Prefix Prepared Measurements)
set_option maxRecDepth 4096

open Restoration (bulk_middle trace_middle)

theorem actual_prefix (x : Prepared w cal A Λ β d M ε D Z r H hn hc) :
    Actual B P := by
  obtain ⟨Ω,m,S,o,s,h⟩ := x.input.prior.data
  exact ⟨x.physical,x.data.stop,Ω,m,S,o,s,h.physical⟩

def Available (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z η : ℝ) (n : ℕ) : Prop :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n} {r : ℕ},
    Prepared w cal A Λ β d M ε D Z r H hn hc → Restore.Ready w B A.A η P

theorem available (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M ε D Z : ℝ) (h : w.γ < η) (bp : 0 < β) :
    ∀ᶠ n : ℕ in atTop, Available w cal A Λ β d M ε D Z η n := by
  filter_upwards [bulk_middle h bp,
    trace_middle (w.hβ.trans (w.hβγ.trans h)) (bulkTraceConst_pos B w.β) A.ap]
    with n m q P hn hc H r x
  obtain ⟨Ω,meas,S,o,s,y⟩ := x.input.prior.data
  have e := y.physical.2.2.2.1
  subst s
  obtain ⟨co,groups,rem⟩ := y.bulk
  have a := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co
  refine ⟨?_,fun i => (a i).2.2,?_⟩
  · intro i t ht
    exact (rem i _ (a i) t ht).trans (m t (ht.2.trans (y.physical.2.1.trans B.hT_le_one)))
  intro i j ne low t ht
  apply (localPair_trace_of_bulk y.physical hn A.ap groups ne ht).2.trans
  rw [x.data.size]
  exact q _ low

structure Bounds (p : Scales.Tiny w ε) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β M K d D Z η : ℝ) (k n : ℕ) : Prop where
  curv : Curvature B
  reg : ExteriorBounds.Regime w cal A
  data : Response.Uniform p cal A Λ M K d D Z k n
  large : Scales.maximum w ≤ η
  small : w.γ < η
  allReady : Available w cal A Λ β d M ε D Z η n
  cost : Extra w cal A n
  thresh : ExteriorBounds.Thresh cal w A n

end
end CoulombR12.BridgeEstimates
