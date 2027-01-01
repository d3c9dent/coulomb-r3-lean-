import CoulombR12.ChordSection.Projection

/-! Pay the remaining marked reading with the full joint test, including the moving block anchor. -/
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

include r₀ off acc inside sub price in
lemma bill (np : ¬paired a₀.q h.slot.val) (tag : tagged a₀.F a₀.q h.slot.val) :
    inverse F.base A n (L.speed h.slot.val) *
      (volume.prod (laws w cal A v L a₀.F h.slot.val)) (roots E h v) ≤ power n (exponent A v τ) := by
  refine FullMark.encounter_fullmark (β:=β) (i:=a₀.i) (m:=a₀.mode) (o:=false) (t₀:=0)
    (Y₀:=a₀.S) (α:=a₀.turn) (root:=a₀.origin) (use:=∅) (s:=0) r₀.ready price tag ?_
  rintro x ⟨g,ξ,k,z,e,hp⟩
  obtain ⟨P,hn,hc,f,a,y,l⟩ := single r₀ off acc inside ξ (sub k) e hp
  exact ⟨P,hn,hc,times f,points f z,a,l,((y _ (mem h.slot)).trans (update_self ..)).symm,
    fun v => (np v).elim⟩

include r₀ off cut cyc sz acc inside pr me sub price box in
theorem marked (tag : tagged a₀.F a₀.q h.slot.val) :
    ∃ G, MeasurableSet G ∧ extract a₀ '' E ⊆ G ∧
      inverse F.base A n (L.speed h.slot.val) * innerLaw (laws w cal A v L a₀.F) (internal a₀) G ≤
        power n (share A v χ τ) * SelectedPins.cost F w A J₀ n := by
  by_cases t : paired a₀.q h.slot.val
  · exact project_block r₀ off cut cyc sz acc inside pr me sub price box t
  obtain ⟨G,m,s,l⟩ := project r₀ off cut cyc sz acc inside pr me sub t
  refine ⟨G,m,s,(mul_le_mul_right l _).trans ?_⟩
  have p := bill r₀ off acc inside sub price t tag
  have nn := r₀.sizes.nn
  have χ₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) r₀.lim.vp).trans r₀.lim.small
  have pc : Interior.overhead A v + exponent A v τ ≤ share A v χ τ := by
    unfold AnchorMeasure.share AnchorMeasure.loss
    linarith
  rw [mul_left_comm]
  refine (mul_le_mul_right p _).trans ?_
  rw [mul_right_comm,←power_plus (zero_lt_one.trans_le nn)]
  exact mul_le_mul_left (power_le nn pc) _

end
end CoulombR12.ChordSection
