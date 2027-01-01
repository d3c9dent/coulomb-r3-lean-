import CoulombR12.ChordSection.Marked
import CoulombR12.ChordSection.Ordinary

/-! The chord saving pays the anchor projection and the prescribed interval installment for both choices of the main edge. -/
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

open IntervalMarks (allowance)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
variable {θ : ℝ} {p₀ : LocalTestParams}
    (terms : IntervalCost.Terms w A p₀ θ v η τ d)
    (info : Info obs cal d M ε v η μ₁ k b J₀ J₁)
    (cash : fee F w cal A n ≤ power n (p₀.nu/4))

lemma spare : 25*μ₁ ≤ Initial.ud := by
  norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η,Initial.ud]

lemma main_size (a₀ : Specification.Route w H) :
    (Specification.insideCost a₀.q a₀.J:ℝ) ≤ 2*w.g := by
  exact_mod_cast VelocityTest.inside_le a₀

include info terms in
lemma mark_bound (a₀ : Specification.Route w H) :
    power n (allowance w p₀) *
      (power n (AnchorMeasure.share A v μ₁ τ) * SelectedPins.cost F w A J₀ n) ≤
        ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ * Seeds.target θ v a₀ := by
  have nn := info.sizes.nn
  have p := zero_lt_one.trans_le nn
  rw [SelectedPins.cost,←mul_assoc,←mul_assoc,mul_comm _ (ENNReal.ofReal _ ^ J₀),
    ←power_plus p,←power_plus p,Seeds.target]
  apply mul_le_mul_right
  apply power_le nn
  have q := terms.marked
  unfold MarkCost.Margin at q
  unfold AnchorMeasure.share AnchorMeasure.loss FullMark.exponent
  linarith only [q.trans (min_le_right ..),spare,
    mul_le_mul_of_nonneg_left (main_size a₀) terms.vp.le]

include info terms cash in
lemma plain_bound (a₀ : Specification.Route w H) :
    power n (allowance w p₀) *
      (fee F w cal A n * power n (-1+6*p₀.chi) * power n (Interior.overhead A v) *
        SelectedPins.cost F w A J₀ n) ≤
        ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ * Seeds.target θ v a₀ := by
  have nn := info.sizes.nn
  have p := zero_lt_one.trans_le nn
  apply (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left cash _) _) _) _).trans
  rw [SelectedPins.cost,←mul_assoc,←mul_assoc,mul_comm _ (ENNReal.ofReal _ ^ J₀),Seeds.target]
  apply mul_le_mul_right
  repeat rw [←power_plus p]
  apply power_le nn
  have q := terms.ordinary
  unfold IntervalQuick.Margin at q
  unfold Interior.overhead
  linarith only [q,info.lim.base,info.lim.small,terms.vp,spare,
    mul_le_mul_of_nonneg_left (main_size a₀) terms.vp.le]

end
end CoulombR12.ChordSection
