import CoulombR12.CycleStage.Catalog

/-! Every first cycle alarm enters a single test catalogue with unit charge. -/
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

open PairStage (sizes amount)
open Coordinates.Range (Mode)
open Allocation (Collection Members)
variable {B₀ : ℝ≥0∞} {G : Collection w (sizes (n:=n))}
    (cat : Catalog obs cal d M ε θ v η C k b B₀ G)
    (small : w.α ≤ A.ψ/20)

include caps ep fresh small in
lemma funded (st : Stage F w A β η k obs.hn (obs.hc x₁) i₁ i₂ I (graphOf a₀) E)
    (co : Compatible w F.base A β k obs.hn (obs.hc x₁) a₀)
    (ok : ready obs ε η k a₀ x₁) (cut : a₀.cut = none) :
    Funded obs ε η (PairStage.debt w A) k a₀ x₁ :=
  ⟨ok,⟨co.proper,cut,st.gr.done.2.2.2.2.1⟩,co,
   (st.budget (obs.first x₁) ep caps).trans (add_le_add_left small _),
   st.paid (obs.first x₁) ep caps fresh⟩

include cat caps ep fresh small info pay growth zp in
lemma admits (h : obs.cycle x₁) :
    ∃ g, Members G g ∧ g.Admits obs cal d M ε v η k b x₁ := by
  obtain ⟨g',mem,p⟩ := focus cat x₁
  obtain ⟨i,j,I,J,E,st⟩ := trigger (obs.first x₁) growth pay.tests zp
    pay.opt.prep.delta pay.opt.prep.term h
  refine ⟨g',mem,Unit,inferInstance,fun _ => 1,fun _ => J,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I,st.gr⟩,fun H sub => ⟨⟨0,by simp [sizes]⟩,rfl,?_⟩⟩
  intro member
  obtain ⟨q,mq⟩ := st.gr.done.2.2.2.1.nonempty
  let ξ : (J.comap H.hom).verts := ⟨⟨q,sub.1 mq⟩,mq⟩
  by_cases off : ∀ i ∈ J.edgeSet, ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x₁) i)
  · obtain ⟨cut,a,y,z,U,V,ne,plan,g⟩ := slots pay info st off sub
    refine ⟨ξ,cut,a,?_⟩
    intro a₀ eq co _ gp
    have eq₁ : J = graphOf a₀ := by
      rw [graphOf,(Mode.specified.inj eq).1,Specification.within sub]
    have sel : Spread.removed a₀ = demand cal w A obs.hn (obs.hc x₁) y :=
      (congrArg (Spread.marked H) eq).trans g
    rw [eq₁] at st member off
    exact p _ ((cat ⟨⟨H,a₀⟩,⟨0,by simp [sizes]⟩⟩).2.2.1 ⟨x₁,I,E,i,j,y,z,U,V,ne,st,off,plan,sel,
      ⟨member,⟨st.gr.done.2.2.2.1,st.gr.done.2.2.2.2.1,st.gr.done.2.1⟩,
        gp,co.res,co.dist,co.main⟩,co⟩)
  refine ⟨ξ,none,by intro _ e; contradiction,?_⟩
  intro a₀ eq co _ gp
  have eq₁ : J = graphOf a₀ := by
    rw [graphOf,(Mode.specified.inj eq).1,Specification.within sub]
  rw [eq₁] at st member off
  have u := funded ep caps fresh small st co
    ⟨member,⟨st.gr.done.2.2.2.1,st.gr.done.2.2.2.2.1,st.gr.done.2.1⟩,
      gp,co.res,co.dist,co.main⟩ (LaunchCost.identify eq).1
  exact p _ ((cat ⟨⟨H,a₀⟩,⟨0,by simp [sizes]⟩⟩).2.2.2 x₁ u (fun h => off (u.unmarked h)) st.cyclic)

end
end CoulombR12.CycleStage
