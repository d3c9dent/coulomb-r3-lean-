import CoulombR12.LoneTree.Isolation
import CoulombR12.LoneTree.Third
import CoulombR12.LoneTree.Grid

/-! Outside the paid cases, isolate one adjacent ordinary forest edge and retain the hypotheses for the two measured pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LoneTree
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


open Dates (middle Valid admitted band centred)
open Specification (Route)
variable {B : VlasovBackground} {E : Finset (Sym2 (Fin n))} {i₀ : Sym2 (Fin n)}
    {f₀ : Sym2 (Fin n) → LocalEdge P}
    (empty : marks a₀ = ∅) (mj : j ∈ internal a₀)
    (rk : graphNullity (graphOf a₀).coe = 0) (main : label a₀.q j = name z.e)
open CentralDate (single clear plain)
open TreeVolume (Config pre)
open Admission (Eligible domain)
open PairTree (bill bill_meas)
open Restriction (localCost)
open JumpSeat (trial)
variable {K : ℝ≥0∞} {μ : ℝ} {mask : X → Prop}
    {bins : Set (PhasePoint × RoughPin)} (me : MeasurableSet bins)
    {u : MeasurableSet (domain obs d M ε η k (b+1) a₀ mask)}
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (ticket : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x)
      H (single F A a₀ obs.hn (obs.hc z.x) j))
    (rel : Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t₁ j)))
      (obs.paths z.x) (project a₀.q t₁) (boxScaleP0 n v) y₁)
open PlainJump (Frame Event)
open PlainPrice (Bounds Good)
open PlainTree (Fits Hit debit)

open CrudeMark (large Major)
open FirstEquality (power_zero)
open PlainJump (ceiling)
variable {h ν α : ℝ} (vp : 0 ≤ v) (enough : 1 ≤ b)
open PeakTree (Core Terms gap Index level)
variable (terms : Terms w A θ η τ) (core : Core F S w cal A M τ n)
    (reg : Dates.Ready cal A w.p Λ d M P) (off : ¬Marks.marked F.base A.ψ e)
    (iso : Isolated F.base e A.ε)
    (alarm : Marks.noMark e σ A.Tbar A.A A.ψ (cell σ F.base.L0) P.t₁)
    (low : primary e ≤ P.N^(101*τ))
open LowTree (Pin Trigger Payment width tolerance observation)
open TreeVolume (spanR)
variable {p : ℝ} (fee : Payment F w cal τ n) (ds : d ≤ τ)
    (op : ¬tagged a₀.F a₀.q j) (ord : j.val ∈ a₀.q.order.forest.edgeSet)
    (qp : 0 < q) (mm : 1 ≤ M) {Y : Set (PhasePoint × RoughPin)}
    (dg : 500*gap A ≤ δ) (gn : γ ≤ 100*gap A)
    {L₀ : ℝ≥0∞}
open FreeCost (Paid Testable)
variable {g₁ g₂ : LocalEdge (obs.paths z.x)} {i₂ : Sym2 (Fin n)}

structure Pair (τ δ : ℝ) (z : Entry obs ε η k a₀) (j l : Ed a₀.q)
    (f : LocalEdge (obs.paths z.x)) : Prop where
  tree : graphNullity (graphOf a₀).coe = 0
  mj : j ∈ internal a₀
  main : label a₀.q j = name z.e
  ml : l ∈ internal a₀
  next : label a₀.q l = name f
  adj : z.e.Adj f
  event : Trigger F.base A τ z.e
  fast : (obs.paths z.x).N^(-50*gap A) ≤ z.e.initialScale
  dg : 500*gap A ≤ δ
  du : δ < 2
  lower : (obs.paths z.x).N^δ ≤ Marks.weight f σ A.Tbar A.A
  upper : Marks.weight f σ A.Tbar A.A ≤ (obs.paths z.x).N^(δ+2*τ)
  near : Marks.low z.e σ A.Tbar A.A (δ+2*τ)
  alone : Marks.low f σ A.Tbar A.A (100*gap A)
  iso : Isolated F.base f A.ε
  cut : large z j δ
  last : ¬large z j (δ+50*gap A)

variable {j₂ : Ed a₀.q} (pair : Pair τ δ z j j₂ g₁)

include pair in
lemma Pair.ne : j ≠ j₂ := by
  intro h
  exact VelocityTest.name_ne obs.hn (obs.hc z.x) pair.adj
    (pair.main.symm.trans ((congrArg (label a₀.q) h).trans pair.next))

include pair empty in
lemma Pair.unmarked : ¬Marks.marked F.base A.ψ g₁ := by
  have h := (clear z empty pair.ml).2.2
  rw [pair.next,name,labels_inverse] at h
  exact h

def Remainder (τ : ℝ) (z : Entry obs ε η k a₀) :=
  ∃ i : Index τ, ∃ j l f, Pair τ (FreeCost.price A τ i) z j l f

include terms core z pay empty rk main mj in
theorem split (small : Small F.base w A τ n)
    (low : primary z.e ≤ (obs.paths z.x).N^(101*τ)) :
    Paid τ z ∨ Remainder τ z := by
  have reg := (pay.survey.post z.x).1
  have nn : 1 ≤ (obs.paths z.x).N := by linarith [reg.setup.n₃]
  obtain ⟨off,iso,alarm⟩ := CentralDate.alarm z empty mj main
  have event := LowTree.trigger terms core reg off iso alarm low
  obtain ⟨i,h,u⟩ := select terms reg event
  let δ := FreeCost.price A τ i
  have ge : 500*gap A ≤ δ := le_add_of_nonneg_right (PeakTree.level_nn terms.tp _)
  have he : η < δ := by linarith [terms.small,terms.step,terms.tp]
  have cut := PairTree.neighbor_rebate terms.ep terms.caps z rk main he h
  rcases le_total z.e.initialScale ((obs.paths z.x).N^(-50*gap A)) with s|s
  · rw [neg_mul] at s
    exact Or.inl ⟨i,Or.inl ⟨rk,event,⟨j,main,cut⟩,s,u⟩⟩
  by_cases paid : large z j (δ+50*gap A)
  · exact Or.inl ⟨i,Or.inr ⟨rk,event,⟨j,main,paid⟩,by rw [neg_zero,Real.rpow_zero];exact min_le_left ..,u⟩⟩
  obtain ⟨f,adj,big⟩ := h
  obtain ⟨m,q⟩ := PairTree.neighbor z adj he big
  have ne := (VelocityTest.name_ne obs.hn (obs.hc z.x) adj).symm
  have lone := no_third z rk main terms m ne q paid (light terms reg event s)
  have a := pay.opt.prep
  have c := core.bills (obs.first z.x) (obs.good z.x).start a.delta a.term
  have ok := isolated reg small c lone
  rw [(Marks.wt_cont reg.setup.h0 (show 0 < σ from F.base.hT) A.tp A.ap reg.setup.n₃ f).2] at big
  have du : δ < 2 := lt_of_not_ge fun g => (ceiling_weight terms core reg ok).not_ge
    ((Real.rpow_le_rpow_of_exponent_le nn g).trans big)
  obtain ⟨l,y⟩ := WindowTest.kept_core (a:=a₀) rk m
  exact Or.inr ⟨i,j,l.val,f,rk,mj,main,(Chords.inside_mem _).mpr l.property,y,adj,event,s,ge,du,
    big,u du f adj,u du,lone,ok,cut,paid⟩

end
end CoulombR12.LoneTree
