import CoulombR12.CornerLaw.Row

/-! Pay for the omitted double visit in the small-weight case using the adjacent conditional triangle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CornerLaw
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
open ChordReturn (scales)
open CyclePair (Margin mass)
variable (margin : Margin w A θ v τ)

open DoubleVisit (Cheap cap exponent)
open ChordSection (Info)
open CyclePair (Only charge)
open MidTree (Conditions)
variable (ok₀ : Conditions F S w cal A M τ n)
    (cash : Cheap F n τ v)
    (rates : PinRate.Budget F S w A (cell σ F.base.L0/2) (cap F w) τ n)
    (info₀ : Info obs cal d M ε v η μ₀ k (b+1)
      (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (only : Only F A a₀ obs.hn (obs.hc z.x) (debt w A) j)
    (small : Binned.Small (graphOf a₀) (mass F A obs.hn (obs.hc z.x)) δ)
    (mid : δ ≤ 1-μ₁/3)
    (ge : η ≤ δ)
    (r₀ : Info obs cal d M ε v η χ k (b+1)
      (lim w.g k η) (J₁ ∩ Initial.inner F S n))
open RootMove (Chart reset recorded Target DataAt PinsAt)
open Interior (innerLaw)
open Specification (Seat)
open KeplerVolume (Sample)
open DoubleVisit (base ValidPin)
open SingleCycle (Covers)
variable (rel₁ : Seeds.reads (Seat.zero a₀) (obs.paths z.x) (project a₀.q t₁)
      (boxScaleP0 n v) y₁)
    (chart : Chart a₀)
    {V : Fin n → Force σ}
    {κ : ℝ≥0∞} {R₁ r₁ : ℝ}
    (bound : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η)
attribute [local irreducible] Force.go
open SingleCycle (Band Hard)
open TwinTree (own exactPhase)
open ChordReturn (scales)
open CyclePair (Only)
open DoubleVisit (Twice)
open RootLaw (Passes)
variable (grow : RootLaw.Budget F (lim w.g k η) n τ)
    (slot : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
      (single F A a₀ obs.hn (obs.hc z.x) j₂))
open OtherLarge (Heavy Small next tip foot Meets field index)
open ExtraCost (Flag)
open RelativeDate (scale)
variable (heavy : Heavy τ z j₂ δ)
    (dif : label a₀.q j₂ ≠ name z.e)
    (slow : (next z j₂).initialScale ≤ (n:ℝ)^(-32*μ₁))
    (fast : (n:ℝ)^(-32*μ₁) ≤ (next z j₂).initialScale)
    (rule : Law σ n δ τ)
variable (sm : Small F.base w A τ n)
variable {g₀ : RoughPin} {U₁ : Force σ} {u₁ : Flag}
    (light : Marks.weight e σ A.Tbar A.A ≤ (n:ℝ)^μ₁)
    (lg : PairStage.Log cal A n τ)
open JumpTest (cap_one)
open CutPath (Line chord vertex edge)
open OtherBudget (Kept)
variable {D₀ : ℝ} {d₀ : Line a₀ (lim w.g k η)}
    (budget : CutTest.Budget F S w A n (lim w.g k η) D₀ τ)
    (same : chord d₀ = name z.e)
    (missing : ¬Kept z)
    (lo : μ₀/2 ≤ δ) (hi : δ ≤ 1-100*μ₁)
open Admission (Sources witnesses extract)
open WindowTest (Ring)
open FirstEquality (Known)
open VelocityTest (code)
open CutControl (Fits)
open Returns.Chart (Twin)
open Restore (untouched)
open RepeatPins (orient orient_time)
variable {g g' : Ed a₀.q → RoughPin} {x₂ : X}
    {r₀' : ℝ} {u₀ : PhasePoint} {p₁ : Twin}
    {y₃ : Sources a₀} {i₃ i₄ : ℕ}
    (hi₃ : i₃ < d₀.len) (hi₄ : i₄ < d₀.len)
    {i₅ i₆ i₇ : Fin n}
open CutCorner (Corner Pair fill)
open SmallSource (source first)
open CutAverage (row)
open CutFree (band)
variable {i₈ : Fin d₀.len} (c₈ : Corner d₀ i₈)
    (aa : CutCorner.Fee F w (lim w.g k η) n)
    {u₈ p₈ : RoughPin} {E₈ : Set RoughPin}

include z pay empty info₀ aa in
lemma extra (d₀ : Line a₀ (lim w.g k η)) (q : ℝ) (i₈ : Fin d₀.len)
    (f : Chart a₀) (L : Volume.Shell a₀.q) :
    CutTest.Extra (laws w cal A v L a₀.F) (power n (-Initial.ud))
      F d₀ 0 f (CutFree.radius n μ₀) q i₈.val i₈.isLt
      (source obs a₀ d M ε η v k b L) (extract a₀) (first a₀) := by
  obtain ⟨c₈⟩ := CutCorner.corner d₀ i₈
  refine Or.inr ⟨_,CutPath.mem d₀ c₈.l.isLt,CutCorner.other c₈,?_⟩
  intro p g E a
  apply price (p₁:=p) (g:=g) z empty info₀ c₈ aa L
  intro u hu
  obtain ⟨e,h⟩ := a u hu
  exact triangle z pay empty info₀ f c₈ (q:=q) (p₈:=e) h

def tests (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε η v : ℝ) (k b : ℕ) (d₀ : Line a₀ (lim w.g k η)) (f : Chart a₀)
    (D₀ τ : ℝ) (L : Volume.Shell a₀.q) :=
  CutFree.tests F S d₀ f D₀ τ μ₀ (fun _ => source obs a₀ d M ε η v k b L)
    (extract a₀) (first a₀)

lemma scales₀ : μ₁ ≤ μ₀ ∧ μ₀ ≤ 1-μ₁/3 := by
  norm_num [μ₀,μ₁,Tree.d₀,Fan.η]

include z info pay empty terms margin info₀ budget aa in
theorem charge (d₀ : Line a₀ (lim w.g k η)) (f : Chart a₀) (L : Volume.Shell a₀.q) :
    power n (debt w A) * innerLaw (laws w cal A v L a₀.F) (internal a₀)
      (tests obs d M ε η v k b d₀ f D₀ τ L) ≤
        CutFree.bill F w A (lim w.g k η) τ * Seeds.target θ v a₀ := by
  have : StandardBorelSpace (Sources a₀) := Admission.standard
  have s := SingleCycle.cost terms margin
  have p := (s.1.trans scales₀.1)
  have h := CutFree.collect (δ:=μ₀) (d₀:=d₀) (f:=f)
    (T:=fun _ => source obs a₀ d M ε η v k b L) (record:=extract a₀) (initial:=first a₀)
    budget s.2 (terms.ep.le.trans p) scales₀.2 (MissingCut.standard z info empty)
    (fun _ => SmallSource.measurable info.len)
    ((Seeds.read_meas _).comp measurable_snd) measurable_fst.fst
    (fun _ i => extra z pay empty info₀ aa d₀ _ i f L)
  refine (mul_le_mul_right h _).trans ?_
  have np := zero_lt_one.trans budget.nn
  rw [mul_assoc (CutFree.bill ..),mul_left_comm,←power_plus np,←power_plus np]
  apply mul_le_mul_right
  apply CyclePair.budget margin budget.nn.le
  unfold CutFree.exponent
  linarith only [terms.tp,scales.1,scales.2.1,scales.2.2]

end
end CoulombR12.CornerLaw
