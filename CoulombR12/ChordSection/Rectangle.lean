import CoulombR12.ChordSection.Projection

/-! For an ordinary main edge localize only its observed velocity and the initial parent phase. -/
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

def restricted (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (v : ℝ) (T₁ : Set (X × Pins.Times n)) (L : Volume.Shell a₀.q)
    (j : Ed a₀.q) (I : Set RoughPin) :=
  witnesses obs a₀ v T₁ L ∩ {ξ | ξ.2.1 j ∈ I}

include len in
lemma measurable_restricted (j : Ed a₀.q) {I : Set RoughPin} (m : MeasurableSet I)
    (u : MeasurableSet T₁) :
    MeasurableSet (restricted obs v T₁ L j I) :=
  (Admission.borel len u).inter (m.preimage ((measurable_pi_apply _).comp measurable_snd.fst))

include r₀ off acc inside in
lemma rectangle (I : Set RoughPin) :
    roots (restricted obs v T₁ L h.slot.val I) h v ⊆
      closedBall (0:PhasePoint) (TreeVolume.spanR F.base w.β + 1) ×ˢ I := by
  rintro e ⟨g,ξ,⟨m,b₀⟩,z,u,a⟩
  have pin : ξ.2.1 h.slot.val = e.2 :=
    (show ξ.2.1 h.slot.val = update g h.slot.val e.2 h.slot.val from
      congrFun (congrArg Prod.snd u) ⟨h.slot.val,mem h.slot⟩).trans (update_self ..)
  refine ⟨?_,pin ▸ b₀⟩
  obtain ⟨x,f,t,y,v₁⟩ := source r₀ off acc inside ξ m u
  have r := (r₀.motions x).bd
  have sz : boxScaleP0 n v ≤ 1 := by
    rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le r₀.sizes.nn)]
    exact Real.rpow_le_one_of_one_le_of_nonpos r₀.sizes.nn (by linarith [r₀.ready.hi])
  rw [v₁] at a
  have c := mem_closedBall.mp a
  rw [dist_eq_norm] at c
  rw [mem_closedBall_zero_iff,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (c.trans sz)
    (VelocityPath.bounded r obs.hn _ (left_mem_Icc.mpr (obs.first x).first.mem.1)))

end
end CoulombR12.ChordSection
