import CoulombR12.OtherEdge.Source

/-! Integrate the signed return through the single and double initial phase projections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OtherEdge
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
open ChordSection (Info zone Path Attain)
open PairFlight (ReturnsTo)
open FirstEquality (Paths minValue minValue_meas)
open ChordData (sharp)
open CoulombR12.Tree (μ₁)
open ChordFlight (spoke_adj spoke_name)
variable {i₀ j₀ : Fin n} {u₀ : a₀.J.verts}

variable (r₀ : Info obs cal d M ε v η χ k b J₀ J₁)
    (off : Plain a₀ h.slot.val) (cut : a₀.cut = none)
    (free : h.free u₀)
    (sz : (internal a₀).card ≤ J₀)
    (acc : Eligible obs cal d M ε k b a₀ false u)
    (more : T₁ ⊆ area obs d M ε η χ k b h u₀)
    (pr : Successive.Proper a₀.q.order)
    {E : Set (Sources a₀)} (me : MeasurableSet E)
    (sub : E ⊆ witnesses obs a₀ v T₁ L)
    (price : FullMark.Prices F w cal A M 2 v τ n J₁)
    (box : AnchorMeasure.ReadyBox F w Z k b n χ)
open Interior (innerLaw)
open FullMark (inverse exponent)
open AnchorMeasure (share)
open ChordSection (roots)

include r₀ off cut free sz acc more pr me sub in
theorem project (np : ¬paired a₀.q h.slot.val) :
    ∃ G, MeasurableSet G ∧ extract a₀ '' E ⊆ G ∧
      innerLaw (laws w cal A v L a₀.F) (internal a₀) G ≤
        power n (Interior.overhead A v) * SelectedPins.cost F w A J₀ n *
          (volume.prod (laws w cal A v L a₀.F h.slot.val)) (roots E h v) := by
  have : StandardBorelSpace (Sources a₀) := Admission.standard
  have mf : Measurable (extract a₀) := (Seeds.read_meas _).comp measurable_snd
  have mo : Measurable (origin a₀ (a₀.turn.father h.slot.val)) :=
    (measurable_pi_apply _).comp measurable_fst.fst
  refine AnchorMeasure.project_single (o:=false) (β:=β) r₀.ready pr (mem h.slot)
    me mf mo (fun ξ m _ _ e _ hp => ChordSection.single r₀ off acc (more.trans (inside h u₀)) ξ (sub m) e hp) ?_
  intro p q
  apply integrate (p:=p) (p':=0) (q:=q) r₀ off cut free sz
  rintro g ⟨ξ,m,z,e,a⟩
  obtain ⟨x,f,t,b₁,y,u⟩ := source r₀ off acc more ξ (sub m) e
  refine ⟨_,x,f,z,t,b₁,⟨by rwa [←u],?_,?_⟩,rfl⟩
  · rw [ite_eq_right np,y _ (mem h.slot),update_self]
  intro j mj ne
  exact (y _ mj).trans (update_of_ne ne _ _)

include r₀ off cut free sz acc more pr me sub price box in
theorem project_block (pa : paired a₀.q h.slot.val) :
    ∃ G, MeasurableSet G ∧ extract a₀ '' E ⊆ G ∧
      inverse F.base A n (L.speed h.slot.val) * innerLaw (laws w cal A v L a₀.F) (internal a₀) G ≤
        power n (share A v χ τ) * SelectedPins.cost F w A J₀ n := by
  have : StandardBorelSpace (Sources a₀) := Admission.standard
  have mf : Measurable (extract a₀) := (Seeds.read_meas _).comp measurable_snd
  have mo (i : H.verts) : Measurable (origin a₀ i) :=
    (measurable_pi_apply _).comp measurable_fst.fst
  refine AnchorMeasure.project_pair (o:=false) (β:=β) r₀.ready r₀.lim pr (mem h.slot) pa price
    me mf (mo (a₀.turn.father h.slot.val)) (mo (a₀.turn.child h.slot.val)) box
    (fun ξ m _ _ e _ hp => ChordSection.both r₀ off acc (more.trans (inside h u₀)) ξ (sub m) e hp) ?_
  intro p
  apply integrate (p:=p.1) (p':=p.2) (q:=0) r₀ off cut free sz
  rintro g ⟨ξ,m,q,z,e,a⟩
  obtain ⟨x,f,t,b₁,y,u⟩ := source r₀ off acc more ξ (sub m) e
  refine ⟨_,x,f,z,t,b₁,⟨by rw [←u]; exact a.1,?_,?_⟩,rfl⟩
  · rw [ite_eq_left pa,←u]
    exact a.2
  intro j mj ne
  exact (y _ mj).trans (update_of_ne ne _ _)

end
end CoulombR12.OtherEdge
