import CoulombR12.BlockHistory.Bound

/-! A test at one physical date with a measured stopping-time restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockHistory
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

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))

open JumpTest (Scale Event)
open PinDensity (nearby scaleP)
open BlockVolume (Index date date_mem)
open BlockCost (Band Price step expense due launchSet)
variable {h μ : ℝ} (pair : paired a₀.q j)
    (sz : Scale A τ ξ μ ρ) (fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n)
    (room : PinDensity.Capacity F (nearby F S n) A.Tbar (JumpTest.cap cal w) M τ n)
    (light : PinDensity.Light w cal A τ n)
    (vp : 0 ≤ v) (margin : 2*ρ+8*τ+10*θ ≤ ξ+δ) (ru : ρ+τ ≤ 1/12)
    (pr : Price F (JumpTest.cap cal w) A.Tbar n τ)
    (band : Band n q h ξ) (ev : Event F.base A τ ξ μ ρ z.e)
    (box : z.e.initialScale ∈ Icc q (2*q))
    (top : primary z.e ∈ Icc h (2*h))

include info pay pair atM sz pr band vp in
theorem single (hs : s ∈ Icc 0 σ) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b
      (limit w F.base A k η * due F (nearby F S n) n q h τ ρ (JumpTest.cap cal w) M A.Tbar θ δ s) U ∧
    ∀ y : Entry obs ε η k a₀, AtMark y j → s ∈ Icc 0 (obs.paths y.x).t₁ →
      CrudeMark.large y j δ →
      (history (obs.paths y.x) s y.e.left,history (obs.paths y.x) s y.e.right -
        history (obs.paths y.x) s y.e.left) ∈ Witness F S w cal n s q h τ ρ →
      y.done d M v b U := by
  have prep := pay.opt.prep
  let msk := fun x : X => s ∈ Icc 0 (obs.paths x).t₁
  have a := Admission.domain_known (obs:=obs) (d:=d) (M:=M) (k:=k) (η:=η) (ε:=ε)
    (b:=b+1) (a₀:=a₀) (mask:=msk) info.len ((FirstEquality.Known.const (0 ≤ s)).both
      (FirstEquality.Known.le measurable_const (Draws.book obs info.len).read.stop))
  have ell := Admission.eligible z.act.proper z.act.cut pay.eta prep.term prep.delta
    (fun x => (pay.survey.post x).1) a
  have ok : JumpSeat.DatesOK obs d M ε η k b a₀ j msk (fun _ => s) := fun _ _ h => h.1
  have me (_ : Volume.Shell a₀.q) : MeasurableSet (bins F S w cal n s q h τ ρ) :=
    measurable
  obtain ⟨U,c,f⟩ := JumpSeat.issue z atM info pay measurable_const me ell ok vp
    (bound (θ:=θ) (δ:=δ) z atM info pair sz pr band hs)
  refine ⟨U,c,?_⟩
  intro y m d₀ r₀ g
  refine f y m d₀ r₀ ?_
  intro L sh t ht z₁ rel
  have p := PairTree.root y m.1 rel
  have e := PairTree.exact_pair y m.1 (PairTree.named y m) (Finset.mem_filter.mp m.2.2.has).1 pair rel
  change FullMark.discard (z₁.2,project a₀.q t j,z₁.1 j) ∈ toMeasurable volume _
  rw [FullMark.discard,p,e,pin,max_eq_left hs.1]
  exact subset_toMeasurable _ _ g

end
end CoulombR12.BlockHistory
