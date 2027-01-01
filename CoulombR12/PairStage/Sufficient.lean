import CoulombR12.PairStage.Book

/-! The complete pair-event reduction with unit charge and one choice per route. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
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
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
open ChordSection (Info zone)
open Admission (witnesses extract Eligible)
open Selection (decode)
open TreeVolume (project pack)
variable {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁} {h : Anchor.Mount a₀}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ δ μ₁)
    (z : Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

open Allocation (Collection Members)
open Coordinates.Range (Mode)
variable {B₀ : ℝ≥0∞} (off : Offers obs d M ε θ v η C k b B₀)
    (growth : Seeds.Growth w D Z β η k n)
    (lg : Log cal A n γ) (g : γ ≤ A.ψ/40) (sm : A.ψ/20 ≤ α₀)
    (zp : 0 ≤ A.ζ)
    {G : Collection w (sizes (n:=n))} (cat : Cat obs d M ε θ v η C k b B₀ G)

include pay growth lg g sm zp cat in
lemma admits (h : obs.pair x₁) :
    ∃ g, Members G g ∧ g.Admits obs cal d M ε v η k b x₁ := by
  obtain ⟨g',mem,p⟩ := focus cat x₁
  obtain ⟨e,I,J,t,con⟩ := choose pay growth lg g sm zp h
  refine ⟨g',mem,Unit,inferInstance,fun _ => 1,fun _ => J,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I,t.gr⟩,fun H sub => ⟨⟨0,by simp [sizes]⟩,rfl,?_⟩⟩
  intro member
  have edge : J.Adj e.left e.right := t.mem
  have left := J.edge_vert edge
  let ξ : (J.comap H.hom).verts := ⟨⟨e.left,sub.1 left⟩,left⟩
  refine ⟨ξ,none,by intro _ e;contradiction,?_⟩
  intro a₀ eq co _ gp
  have eq₁ : J = graphOf a₀ := by
    rw [graphOf,(Mode.specified.inj eq).1,Specification.within sub]
  have z : a₀.ξ.val.val = e.left := congrArg Subtype.val (LaunchCost.identify eq).2
  have cut := (LaunchCost.identify eq).1
  rw [eq₁] at t member
  have sz := t.gr.done.2.2.2.2.1
  exact p _ ⟨x₁,e,I,t,con,z,⟨co.proper,cut,sz⟩,
      ⟨member,⟨t.gr.done.2.2.2.1,sz,t.gr.done.2.1⟩,gp,co.res,co.dist,co.main⟩,co⟩ rfl

include pay growth lg g sm zp in
theorem sufficient (offer : Offers obs d M ε θ v η C k b B₀) (fin : B₀ ≠ ⊤) :
    Allocation.Suffices obs cal d M ε θ v η C k b 1 (IntervalBook.budget B₀) 0 0
      (Subtype.val '' {x | obs.pair x}) := by
  choose G t using fun j : Specification.Cases w n sizes => offer j.1.2
  have cat : Cat obs d M ε θ v η C k b B₀ G := t
  refine ⟨sizes,G,?_,fun j => (cat j).1.more (IntervalBook.price_bound fin),?_⟩
  · intro H
    simp only [sizes,Nat.cast_one,one_pow,pow_zero,mul_one,one_mul,IntervalBook.budget]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [ENNReal.toReal_nonneg (a:=B₀),one_div_pos.mpr this]
  rintro _ ⟨x,y,rfl⟩
  exact ⟨x,rfl,admits pay growth lg g sm zp cat y⟩

end
end CoulombR12.PairStage
