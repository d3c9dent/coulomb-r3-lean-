import CoulombR12.MidTree.Bounds

/-! All readings of the central request on the neighbour satisfy one of the eight measurable tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MidTree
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
open LoneTree (Pair)
open PlainTree (mpin)
variable {j₂ : Ed a₀.q} (pair : Pair τ δ z j j₂ g₁)
    (ml : j₂ ∈ internal a₀) (ne : j ≠ j₂)
    {U₀ : Set (RoughPin × PhasePoint × RoughPin)} (mU : MeasurableSet U₀)
    {J₀ : ℕ} (abo : Volume.OrdinaryFees w F.base A n) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (pl : Plain a₀ j)

open FixedForce (Law Funds Strong Regime)
open CoreForce (Follows)
open SignedFlight (Side)
open ExtraReading (factor)
open Marks (raw)
open VelocityPath (Controlled Smooth errorFee)
open Returns (Force growth growth_pos)
open TwinTree (Within Space Read)
open ExtraCost (tests)
variable {i₃ i₄ i₅ : Fin n} {U₁ : Force σ}
    (fast : (obs.paths z.x).N^(-50*gap A) ≤ g₁.initialScale)
    (mid : δ ≤ 1-100*μ₁)
    (rule : Law σ n δ τ)
    (slot : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
      (single F A a₀ obs.hn (obs.hc z.x) j₂))
    (vel : z.e.initialScale ∈ Icc q (2*q))
    (viewed : Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t₁ j)))
      (obs.paths z.x) (project a₀.q t₁) (boxScaleP0 n v) y₁)
attribute [local irreducible] Force.go

variable (ok : Conditions F S w cal A M τ n)

include z empty pair viewed in
lemma signed :
    ∃ o, ExtraCost.pointOf o (project a₀.q t₁ j₂,y₁.1 j₂) =
      (pin (project a₀.q t₁ j₂),
      history (obs.paths z.x) (pin (project a₀.q t₁ j₂)) g₁.left -
        history (obs.paths z.x) (pin (project a₀.q t₁ j₂)) g₁.right) := by
  have h := TwinTree.relative z empty pair viewed
  rcases Sym2.eq_iff.mp ((RepeatPins.names a₀ j₂).symm.trans pair.next) with a|a
  · rw [a.1,a.2] at h
    exact ⟨false,Prod.ext rfl h⟩
  rw [a.1,a.2] at h
  exact ⟨true,Prod.ext rfl (by simpa [ExtraCost.pointOf,neg_sub] using congrArg Neg.neg h)⟩

include z info pay core pair terms fee ds qp vel ok in
lemma fits {y : KeplerVolume.Sample} (fr : Pin F S w cal A Λ d M τ q z.e y) :
    (obs.paths z.x).r z.e.left z.e.right (pin y.2.1) ≤ q ∧ ExtraReading.radius y/q ≤ σ := by
  have y₀ := (fr.distance terms fee pair.event ds).trans (visits z pay pair)
  have l := lower z info pay terms core pair vel
  refine ⟨y₀.trans ((Real.rpow_le_rpow_of_exponent_le info.sizes.nn
    (by linarith [terms.size] : -(1/2:ℝ)+40*gap A ≤ -51*gap A)).trans l),?_⟩
  rw [ExtraReading.dist_eq fr]
  refine le_trans ((div_le_div_of_nonneg_right y₀ qp.le).trans ?_) ok.start
  rw [div_le_iff₀ qp]
  have np := zero_lt_one.trans_le info.sizes.nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (Real.rpow_pos_of_pos np _).le)
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le info.sizes.nn (by linarith [terms.size,terms.tiny])

include z info pay core pair terms fee ds qp vel ok empty fast mid in
theorem read :
    Read z j j₂ (tests rule F S cal A v (110*gap A) q a₀ j) d M v b := by
  intro t slot y rel
  have x := TwinTree.tested z info pay core.bills empty qp pair slot rel vel
  obtain ⟨i,l,h,a,c⟩ := link pair.adj
  have f := simple z info pay empty terms pair ok a c
  obtain ⟨u,r⟩ := follow z info pay empty terms core pair fast rule slot ok c
  obtain ⟨o,e⟩ := signed z empty pair rel
  have l₀ := lower z info pay terms core pair vel
  have p := fits z info pay terms core fee ds qp pair vel ok x
  let y' := ((project a₀.q t j₂),y.1 j₂)
  have ub := (costs info terms pair.dg mid rule ok (rule.idx (ExtraCost.pointOf o y'))).2.trans l₀
  have ue : (CoreForce.orient u (rule.force (rule.idx (ExtraCost.pointOf o y')))).cost ≤ q := by
    rw [CoreForce.orient_cost];exact ub
  rw [←e] at r
  have v₀ := visits z pay pair
  obtain ⟨w₀,visit⟩ := ExtraReading.read x a pair.event r f ue p.1 (room info terms)
    ((add_le_add (add_le_add le_rfl v₀) le_rfl).trans (combined info terms core)) p.2
  have off := (CentralDate.alarm z empty pair.mj pair.main).1
  apply mem_iUnion.mpr
  refine ⟨(o,u,w₀),subset_toMeasurable _ _ ?_⟩
  exact ⟨x.spatial terms off fee pair.event ds,x.scale,visit⟩

end
end CoulombR12.MidTree
