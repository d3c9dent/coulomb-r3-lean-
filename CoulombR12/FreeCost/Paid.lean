import CoulombR12.FreeCost.Issue

/-! Either a small tested speed or an additional inverse covers the full low-peak loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeCost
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

include info pay empty vp enough terms core fee ds dg gn in
lemma speed (h : margin A τ θ δ γ μ) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (PlainTree.fee w F A k η) U ∧
      ∀ z : Entry obs ε η k a₀, Testable τ δ γ μ z → z.done d M v b U := by
  have np := zero_lt_one.trans_le info.sizes.nn
  choose U c p using fun i : Choices n =>
    issue info pay empty vp enough terms core fee ds (dp np i) dg gn h
  have sum : ∑ _ : Choices n, PlainTree.fee w F A k η * power n (-(2*τ)) ≤
      PlainTree.fee w F A k η := by
    rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_right (mul_le_mul_left (length core.count) _) _).trans_eq ?_
    rw [←power_plus np,add_neg_cancel,power_zero,mul_one]
  refine ⟨⋃ i, U i, Allocation.sum c sum,?_⟩
  intro z a
  have reg := (pay.survey.post z.x).1
  have f := reg.floor z.e
  rw [reg.size] at f
  have u : ((n:ℝ)^2)⁻¹ ≤ z.e.initialScale := by
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul np.le]
    exact (Real.rpow_le_rpow_of_exponent_le info.sizes.nn (by norm_num :
      (↑(2:ℕ):ℝ)* -1 ≤ -(1/3))).trans f
  obtain ⟨i,l⟩ := choose np u (show z.e.initialScale ≤ 1 from min_le_left ..)
  exact z.extend (p i z a l) (subset_iUnion U i)

def price (A : Graph.Settings) (τ : ℝ) (i : Index τ) := 500*gap A+level τ i

def Paid (τ : ℝ) (z : Entry obs ε η k a₀) :=
  ∃ i : Index τ,
    let ν₁ := price A τ i
    Testable τ ν₁ (50*gap A) ν₁ z ∨ Testable τ ν₁ 0 (ν₁+50*gap A) z

def charge (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings)
    (k : ℕ) (η τ : ℝ) :=
  (Fintype.card (Index τ):ℝ≥0∞) * (PlainTree.fee w F A k η + PlainTree.fee w F A k η)

lemma finite (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings)
    (k : ℕ) (η τ : ℝ) : charge w F A k η τ ≠ ⊤ := by
  unfold charge PlainTree.fee limit
  finiteness

include info pay empty vp enough terms core fee ds in
theorem paid :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (charge w F A k η τ) U ∧
      ∀ z : Entry obs ε η k a₀, Paid τ z → z.done d M v b U := by
  have a (i : Index τ) : 500*gap A ≤ price A τ i :=
    le_add_of_nonneg_right (PeakTree.level_nn terms.tp _)
  have tp := terms.tp
  have sm := terms.small
  choose U c p using fun i : Index τ =>
    speed info pay empty vp enough terms core fee ds (a i)
      (show 50*gap A ≤ 100*gap A by linarith)
      (μ:=price A τ i) (by unfold margin tolerance LowTree.width;linarith [terms.expense])
  choose V r f using fun i : Index τ =>
    speed info pay empty vp enough terms core fee ds (a i)
      (show 0 ≤ 100*gap A by linarith)
      (μ:=price A τ i+50*gap A) (by unfold margin tolerance LowTree.width;linarith [terms.expense])
  refine ⟨⋃ i, U i ∪ V i, Allocation.sum (fun i => IntervalPool.join (c i) (r i))
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];exact le_rfl),?_⟩
  rintro z ⟨i,t⟩
  have l := subset_iUnion (fun i => U i ∪ V i) i
  rcases t with y|y
  · exact z.extend (p i z y) (subset_union_left.trans l)
  exact z.extend (f i z y) (subset_union_right.trans l)

end
end CoulombR12.FreeCost
