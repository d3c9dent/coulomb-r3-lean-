import CoulombR12.CycleStage.Entry

/-! Lift a deletion to the actual inner graph. Both quantile bands are fixed before the route. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleStage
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
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)

variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ (PairStage.debt w A) μ₁)
    (growth : Seeds.Growth w D Z β η k n) (tests : Pruning.Tests w β k)
    (zp : 0 ≤ A.ζ)

open Reduction.Blocks (embedEdge)
open Spread (onEdges removed)
open Coordinates.Range (Mode)

lemma lift {J₀ : H.coe.Subgraph} (cy : loopSet ⊤ E)
    (sub : (↑E : Set _) ⊆ (J₀.map H.hom).edgeSet) {e₀ : Sym2 (Fin n)} (m : e₀ ∈ E)
    (off : ∀ i ∈ (J₀.map H.hom).edgeSet, ¬Marks.marked F.base A.ψ (labels hn hc i))
    (cal : Calibration F.base) (w : Coordinates.Range) :
    ∃ cut : Option (Sym2 J₀.verts), Seeds.Allowed F.base A hn hc cut ∧
    cut.map (onEdges J₀) = demand cal w A hn hc e₀ := by
  obtain ⟨E₁,q,rfl⟩ := Spread.inner_loop cy sub
  have free := off e₀ (sub m)
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  unfold demand
  split
  · refine ⟨some e,?_,rfl⟩
    rintro f h
    obtain rfl := Option.some.inj h
    rw [Spread.onEdges_eq] at free
    exact ⟨cyclic_iff.mpr ⟨E₁,q,u⟩,free,fun i p t => (off i p t).elim⟩
  exact ⟨none,fun _ h => by contradiction,rfl⟩

include info pay in
lemma lane (x : X) {l : ℕ} (hl : l ≤ w.g) :
    Moments.Lane cal A w Λ d M l (obs.paths x) :=
  info.ready.regular.data.lane l hl (pay.survey.post x).1 ((obs.first x).local_end l (by omega))

include info pay in
lemma slots (st : Stage F w A β η k obs.hn (obs.hc x₁) i₁ i₂ I J E)
    (off : ∀ i ∈ J.edgeSet, ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x₁) i))
    (sub : J ≤ H) :
    ∃ (cut : Option (Sym2 (J.comap H.hom).verts)),
      Seeds.Allowed F.base A obs.hn (obs.hc x₁) cut ∧
      ∃ (y z : Sym2 (Fin n)) (U V : Set ℝ) (ne : E.Nonempty),
        Outer.Span F.base A (labels obs.hn (obs.hc x₁)) E
          (Outer.delta F.base A (labels obs.hn (obs.hc x₁)) E ne) y z U V ∧
        cut.map (onEdges (J.comap H.hom)) = demand cal w A obs.hn (obs.hc x₁) y := by
  have bound := loop_card st.cy
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,z,U,V,q⟩ := Outer.choose (lane pay info x₁ st.row)
    (fun i m => off i (st.subset m)) bound ne
  obtain ⟨cut,h,g⟩ := lift (J₀:=J.comap H.hom) st.cy
    (by rw [Specification.within sub]; exact st.subset) q.ext
    (by rw [Specification.within sub]; exact off) cal w
  exact ⟨cut,h,y,z,U,V,ne,q,g⟩

end
end CoulombR12.CycleStage
