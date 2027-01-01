import CoulombR12.CyclePair.Issue

/-! The full product mass is enough if the two inverse weights by themselves reach the local target. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePair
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


open VelocityTest (Two)
open Restriction (corrected)
open PairStage (debt)
open CoulombR12.Tree (μ₀)
variable (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (co : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (loss : Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ ρ)
    (big : w.ζ < μ₁)
    {i₁ : Sym2 (Fin n)}

open Interior (innerLaw)
open Selection (decode)
open Specification (Seat)
variable {T₂ : Set (X × Pins.Times n)} {me₂ : MeasurableSet T₂}
    (ok₂ : Eligible obs cal d M ε k (b+1) a₀ false me₂)
    {G : Volume.Shell a₀.q → Set (Inner (internal a₀))}
    (mg : ∀ L, MeasurableSet (G L)) {R : ℝ≥0∞}

def room (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) := Interior.size (spanR F.base w.β) * limit w F.base A k η

lemma finite (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) : room F w A k η ≠ ⊤ :=
  ENNReal.mul_ne_top (measure_closedBall_lt_top ..).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

def ball (F : FlowData a σ) (a₀ : Route w H) : Set (Inner (internal a₀)) :=
  closedBall (0 : PhasePoint) (spanR F.base w.β) ×ˢ Set.univ

lemma measured (F : FlowData a σ) (a₀ : Route w H) : MeasurableSet (ball F a₀) :=
  measurableSet_closedBall.prod MeasurableSet.univ

include info empty co in
lemma gross (size : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η)
    (L : Volume.Shell a₀.q) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (ball F a₀) ≤ room F w A k η := by
  have c := Interior.ordinary (L:=L) info.ready size (IntervalPrice.pair_tag co)
  rw [empty,Finset.sdiff_empty,Restriction.mass,←Finset.prod_attach (internal a₀)] at c
  rw [ball,innerLaw,Measure.prod_prod,Measure.pi_univ]
  exact mul_le_mul_right c _

include info pay in
theorem bulk (a₁ : Route w H) (em : marks a₁ = ∅) :
    ∃ U : Set (Test a₁), Issued obs M ε Z v C θ η k b (room F w A k η) U ∧
      ∀ x : X, Active a₁ (lim w.g k η) → ready obs ε η k a₁ x →
        Compatible w F.base A β k obs.hn (obs.hc x) a₁ →
        charge F A a₁ obs.hn (obs.hc x) ≤ Seeds.target θ v a₁ →
        Captured obs d M v k b a₁ x U := by
  by_cases has : ∃ x : X, Active a₁ (lim w.g k η) ∧
      Compatible w F.base A β k obs.hn (obs.hc x) a₁
  · obtain ⟨x,g,h⟩ := has
    have prep := pay.opt.prep
    have m := Admission.domain_known (obs:=obs) (d:=d) (M:=M) (k:=k) (η:=η) (ε:=ε)
      (b:=b+1) (a₀:=a₁) info.len (FirstEquality.Known.const True)
    have acc₀ := Admission.eligible g.proper g.cut pay.eta prep.term prep.delta
      (fun x => (pay.survey.post x).1) m
    obtain ⟨U,i,r⟩ := issue (G:=fun _ => ball F a₁) (R:=Seeds.target θ v a₁)
      (K:=room F w A k η) pay acc₀ (fun _ => measured _ _) (fun L => by
        rw [mul_comm _ (Seeds.target ..)]
        exact mul_le_mul_right (gross info em h g.small L) _)
    refine ⟨U,i,fun y _ a _ c => r _ c ⟨a₁.free,rfl,Admission.request a₁ a.2.2.1,?_⟩⟩
    intro t ht
    have u : (y,t) ∈ domain obs d M ε η k (b+1) a₁ (fun _ => True) :=
      ⟨trivial,a,Admission.shift ht⟩
    refine ⟨u,fun L _ z₀ q => ⟨?_,trivial⟩⟩
    change z₀.2 ∈ closedBall _ _
    rw [mem_closedBall_zero_iff,q.root]
    exact VelocityPath.bounded (info.motions y).bd obs.hn _
      ⟨le_max_right ..,(acc₀ y t u).real.fits _⟩
  obtain ⟨u,h⟩ := IntervalPool.idle pay a₁ θ
  exact ⟨{u},h.more bot_le,fun x g _ c => (has ⟨x,g,c⟩).elim⟩

end
end CoulombR12.CyclePair
