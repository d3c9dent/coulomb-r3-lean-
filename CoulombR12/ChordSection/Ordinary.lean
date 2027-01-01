import CoulombR12.ChordSection.Rectangle

/-! Account for the main velocity level at an unpaired anchor using the original grid normalization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordSection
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
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {p p' : PhasePoint} {q : RoughPin} {f f' g g' : Ed a₀.q → RoughPin}
open FirstEquality (Known fixed_label)
open IntervalRemaining (Sparse)
open Admission (witnesses extract origin Sources Eligible domain)
open Monitor (α₀)
variable (len : a = A.Tbar)

variable (r₀ : Info obs cal d M ε v η χ k b J₀ J₁)
    (off : Plain a₀ h.slot.val) (cut : a₀.cut = none)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (sz : (internal a₀).card ≤ J₀)
    (acc : Eligible obs cal d M ε k b a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η χ k b h)
    (pr : Successive.Proper a₀.q.order)
    {E : Set (Sources a₀)} (me : MeasurableSet E)
    (sub : E ⊆ witnesses obs a₀ v T₁ L)
    (price : FullMark.Prices F w cal A M 2 v τ n J₁)
    (box : AnchorMeasure.ReadyBox F w Z k b n χ)
open Interior (innerLaw)
open FullMark (inverse exponent)
open AnchorMeasure (share)

open IntervalPrice (region charge Useful)
open IntervalVolume (volumeFee)
open VelocityVolume (area)
variable {p₀ : LocalTestParams} {V : ℝ}

def fee (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (n : ℕ) :=
  ENNReal.ofReal 6 * volumeFee w cal A n * area F w

lemma mild (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) : Spread.Mild (fee F w cal A) :=
  ((Spread.Mild.real _).mul (IntervalVolume.fee_mild w cal A)).mul
    (Spread.Mild.const (show area F w ≠ ⊤ from (measure_closedBall_lt_top ..).ne))

include r₀ in
lemma compact (np : ¬paired a₀.q h.slot.val) (use : Useful n p₀ V)
    (L : Volume.Shell a₀.q) :
    charge cal A p₀ V a₀.F L h.slot.val *
      laws w cal A v L a₀.F h.slot.val (region cal w n p₀ V h.slot.val) ≤
        ENNReal.ofReal 6 * power n (-1+6*p₀.chi) * volumeFee w cal A n := by
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast obs.hn
  have c := IntervalVolume.grid nn use h.slot.val
  rw [IntervalVolume.trials,ite_eq_right np,Nat.cast_one,one_mul] at c
  refine (IntervalVolume.compensated nn r₀.ready.fees ((Volume.top_pos w).le.trans r₀.ready.lo)
    r₀.ready.hi use.1 cal L a₀.F p₀ h.slot.val).trans ?_
  rw [mul_left_comm,mul_comm]
  exact mul_le_mul_left c _

include r₀ off cut cyc sz acc inside pr in
theorem ordinary (np : ¬paired a₀.q h.slot.val) (use : Useful n p₀ V)
    (L : Volume.Shell a₀.q) :
    ∃ G, MeasurableSet G ∧
      extract a₀ '' restricted obs v T₁ L h.slot.val (region cal w n p₀ V h.slot.val) ⊆ G ∧
      charge cal A p₀ V a₀.F L h.slot.val * innerLaw (laws w cal A v L a₀.F) (internal a₀) G ≤
        fee F w cal A n * power n (-1+6*p₀.chi) * power n (Interior.overhead A v) *
          SelectedPins.cost F w A J₀ n := by
  let j := h.slot.val
  let I := region cal w n p₀ V j
  let E := restricted obs v T₁ L j I
  have me : MeasurableSet E := measurable_restricted r₀.len j (IntervalPrice.region_meas ..) u
  obtain ⟨G,m,y,d⟩ := project r₀ off cut cyc sz acc inside pr me inter_subset_left np
  have a := measure_mono (μ:=volume.prod (laws w cal A v L a₀.F j))
    (rectangle (L:=L) r₀ off acc inside I)
  rw [Measure.prod_prod] at a
  refine ⟨G,m,y,(mul_le_mul_right (d.trans (mul_le_mul_right a _)) _).trans ?_⟩
  have c := compact r₀ np use L
  let B := power n (Interior.overhead A v)*SelectedPins.cost F w A J₀ n
  change _ * (B * (area F w * laws w cal A v L a₀.F j I)) ≤ _
  rw [←mul_assoc B,mul_left_comm]
  exact (mul_le_mul_right c _).trans_eq (by unfold B fee; ring)

end
end CoulombR12.ChordSection
