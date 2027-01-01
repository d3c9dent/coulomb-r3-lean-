import CoulombR12.ChordSection.Budget
import CoulombR12.IntervalCost.Apply

/-! Select the marked or the ordinary estimate on each shell, using the common charge for a single chord. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChord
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
    {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {r M₀ : ℕ} {θ V : ℝ} {p₀ : LocalTestParams}
open Reduction (lim)
open IntervalMarks (allowance)
open IntervalRemaining (Slow)
open IntervalPermit (Entry)
open IntervalPool (limit)
open IntervalPrice (region charge)
open Admission (witnesses extract origin Sources Eligible)
open ChordSection (Info restricted zone)
open CoulombR12.Tree (μ₁)
open Monitor (α₀)
open Seeds (Test)
open Allocation (Issued)
open Selection (decode)
open VelocityTest (name)
variable (fr : IntervalCost.Frame F S w cal A Λ β d M ε D Z c d₁ D₁ v C θ η τ k b m r M₀ J₁ obs p₀)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (cash : ChordSection.fee F w cal A n ≤ power n (p₀.nu/4))
    (c₀ : Entry obs ε η k a₀ p₀ V)
    (slow : Slow c₀ μ₁ α₀ h.slot.val)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

def multiplier (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (p : LocalTestParams) (V : ℝ) (a₀ : Specification.Route w H) (j : Ed a₀.q)
    (L : Volume.Shell a₀.q) :=
  if tagged a₀.F a₀.q j then FullMark.inverse F.base A n (L.speed j)
  else charge cal A p V a₀.F L j

def allowed (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (v : ℝ) (T₁ : Set (X × Pins.Times n)) (p : LocalTestParams) (V : ℝ)
    (a₀ : Specification.Route w H) (j : Ed a₀.q) (L : Volume.Shell a₀.q) :=
  if tagged a₀.F a₀.q j then witnesses obs a₀ v T₁ L
  else restricted obs v T₁ L j (region cal w n p V j)

include fr info box cash slow acc inside in
theorem column (L : Volume.Shell a₀.q) :
    ∃ G, MeasurableSet G ∧
      extract a₀ '' allowed obs cal v T₁ p₀ V a₀ h.slot.val L ⊆ G ∧
      power n (allowance w p₀) * (multiplier w cal A p₀ V a₀ h.slot.val L *
        Interior.innerLaw (laws w cal A v L a₀.F) (internal a₀) G) ≤
          limit w F.base A k η * Seeds.target θ v a₀ := by
  have size := Seeds.size c₀.small
  unfold allowed multiplier
  by_cases tag : tagged a₀.F a₀.q h.slot.val
  · rw [ite_eq_left tag,ite_eq_left tag]
    obtain ⟨G,m,z,a⟩ := ChordSection.marked (L:=L) info slow.only slow.default slow.cyclic size
      acc inside c₀.co.proper (Admission.borel fr.len u) Set.Subset.rfl fr.price box tag
    exact ⟨G,m,z,(mul_le_mul_right a _).trans (ChordSection.mark_bound fr.terms info a₀)⟩
  rw [ite_eq_right tag,ite_eq_right tag]
  have np := mt (IntervalPrice.pair_tag c₀.co h.slot.val) tag
  obtain ⟨G,m,z,a⟩ := ChordSection.ordinary info slow.only slow.default slow.cyclic size
    acc inside c₀.co.proper np (c₀.useful fr.large) L
  exact ⟨G,m,z,(mul_le_mul_right a _).trans (ChordSection.plain_bound fr.terms info cash a₀)⟩

end
end CoulombR12.IntervalChord
