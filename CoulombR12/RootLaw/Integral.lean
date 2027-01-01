import CoulombR12.RootLaw.Record

/-! Keep the absolute phase and one or two selected pins while integrating out the remaining tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RootLaw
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

def event (chart : Chart a₀) (j : ↥(internal a₀)) (Y : Set Sample) :=
  {g : RootMove.Space a₀ | (chart.run g,g.2 j) ∈ Y}

lemma known (chart : Chart a₀) (j : ↥(internal a₀)) (m : MeasurableSet Y) :
    MeasurableSet (event chart j Y) :=
  m.preimage (chart.known.prodMk ((measurable_pi_apply j).comp measurable_snd))

def joint (chart : Chart a₀) (j l : ↥(internal a₀)) (Y : Set (RoughPin × Sample)) :=
  {g : RootMove.Space a₀ | (g.2 l,chart.run g,g.2 j) ∈ Y}

lemma joint_known (chart : Chart a₀) (j l : ↥(internal a₀)) (m : MeasurableSet U₀) :
    MeasurableSet (joint chart j l U₀) :=
  m.preimage (((measurable_pi_apply l).comp measurable_snd).prodMk
    (chart.known.prodMk ((measurable_pi_apply j).comp measurable_snd)))

include info pl mj sz in
lemma price (chart : Chart a₀) (L : Volume.Shell a₀.q) (m : MeasurableSet Y) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (event chart ⟨j,mj⟩ Y) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ *
        (volume.prod (laws w cal A v L a₀.F j)) Y := by
  have e : Interior.weight (internal a₀) (event (RootMove.root a₀) ⟨j,mj⟩ Y) 1 =
      PairTree.bill (a₀:=a₀) j Y 1 := by
    funext u
    unfold Interior.weight PairTree.bill
    by_cases h : (u.2,u.1 j) ∈ Y <;> simp [indicator,event,Seeds.read,RootMove.root,h]
  have h := PairTree.integrate info.ready.fees info.lim.vp info.ready.hi sz mj pl cal L m 1
  rw [←e,Interior.expense (known _ _ m),one_mul,one_mul] at h
  exact le_trans (le_of_eq ((RootMove.invariant chart _).measure_preimage
    (known (RootMove.root a₀) ⟨j,mj⟩ m).nullMeasurableSet)) h

include info pl mj ml ne sz in
lemma together (chart : Chart a₀) (L : Volume.Shell a₀.q) (m : MeasurableSet U₀) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (joint chart ⟨j,mj⟩ ⟨j₂,ml⟩ U₀) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ *
        ((laws w cal A v L a₀.F j₂).prod (volume.prod (laws w cal A v L a₀.F j))) U₀ := by
  have e : Interior.weight (internal a₀) (joint (RootMove.root a₀) ⟨j,mj⟩ ⟨j₂,ml⟩ U₀) 1 =
      TwinTree.charge (a₀:=a₀) j j₂ U₀ 1 := by
    funext u
    unfold Interior.weight TwinTree.charge
    by_cases h : (u.1 j₂,u.2,u.1 j) ∈ U₀ <;> simp [indicator,joint,Seeds.read,RootMove.root,h]
  have h := TwinTree.integrate mj info.lim.vp ml ne m info.ready.fees info.ready.hi sz pl cal L 1
  rw [←e,Interior.expense (joint_known _ _ _ m),one_mul,one_mul] at h
  exact le_trans (le_of_eq ((RootMove.invariant chart _).measure_preimage
    (joint_known (RootMove.root a₀) ⟨j,mj⟩ ⟨j₂,ml⟩ m).nullMeasurableSet)) h

end
end CoulombR12.RootLaw
