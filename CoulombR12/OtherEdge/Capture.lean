import CoulombR12.OtherEdge.Column

/-! One measurable test for all rows with a fixed returning child of the marked tree. -/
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
    (z : PairStage.Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    {u₀ : a₀.J.verts} (free : h.free u₀)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (more : T₁ ⊆ area obs d M ε η μ₁ k (b+1) h u₀)
open PairStage (Lone Funded Captured upper measurable_upper debt Entry)
open ChordFlight (mem idx_ne)
open VelocityTest (code)

variable {G₀ : Volume.Shell a₀.q → Set (Inner (internal a₀))}
    (mg : ∀ L, MeasurableSet (G₀ L))
    (sub : ∀ L, extract a₀ '' witnesses obs a₀ v T₁ L ⊆ G₀ L)
    (incl : area obs d M ε η μ₁ k (b+1) h u₀ ⊆ T₁)
    (ex : Extra F A h u₀ obs.hn (obs.hc x₁))

include pay z ex acc mg sub incl in
lemma capture :
    (Admission.trial obs a₀ false u (U:=upper F A δ a₀ h.slot.val G₀)
      (measurable_upper mg F A δ h.slot.val)).Captures obs d M v k b x₁ 1 := by
  have reg := (pay.survey.post x₁).1
  have take (t : Pins.Times n)
      (e : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H a₀.free) :
      (x₁,t) ∈ T₁ := incl ⟨⟨ex,z.sparse⟩,z.ok,Admission.shift e⟩
  refine ⟨a₀.free,rfl,Admission.request a₀ z.ok.2.2.1,?_⟩
  exact Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    reg.toSchedule (fun t e => ⟨(x₁,t),take t e,rfl⟩)
    (fun t e => (acc _ _ (take t e)).real)
    (fun t e _ sh y rel => PairStage.pays_mark z acc sub (take t e) sh y rel)

include pay info price box vp margin z free in
theorem issue :
    ∃ V : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) V ∧
      ∀ x, Lone obs ε η δ μ₁ k a₀ x h.slot.val →
        Extra F A h u₀ obs.hn (obs.hc x) → Captured obs d M v k b a₀ x V := by
  have prep := pay.opt.prep
  have reg := fun x => (pay.survey.post x).1
  have me := measurable (obs:=obs) (d:=d) (M:=M) (ε:=ε) (η:=η) (χ:=μ₁)
    (k:=k) (b:=b+1) info.len h u₀
  have ok := Admission.eligible z.act.proper z.act.cut pay.eta prep.term prep.delta reg me
  choose G mg sub cost using column info price box vp margin z free ok Set.Subset.rfl
  let y := upper F A δ a₀ h.slot.val G
  have mz : ∀ L, Measurable (y L) := measurable_upper mg F A δ h.slot.val
  let t := Admission.trial obs a₀ false me (U:=y) mz
  refine ⟨{t},Allocation.issue pay (Admission.valid ok mz) ?_,fun x a e =>
    ⟨t,rfl,capture pay a ok mg sub Set.Subset.rfl e⟩⟩
  intro p e
  let L := decode p a₀.q a₀.F e
  change Restriction.localCost (laws w cal A v L a₀.F) (internal a₀) (y L) ≤
    limit w F.base A k η * Seeds.target θ v a₀
  unfold y upper
  rw [Interior.expense (mg L),mul_comm _ (power n _),mul_assoc]
  exact cost L



end
end CoulombR12.OtherEdge
