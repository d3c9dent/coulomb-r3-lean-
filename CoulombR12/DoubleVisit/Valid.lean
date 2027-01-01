import CoulombR12.DoubleVisit.Entry

/-! The representative error remains uniform across restored bridges and negative measurement dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleVisit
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
    (light : Marks.weight e σ A.Tbar A.A ≤ (n:ℝ)^δ)
    (lg : PairStage.Log cal A n τ)

open VelocityTest (radExp)
open MidTree (Conditions)
open CoreForce (Follows)
open ChordReturn (Accept)
open Specification (Seat)
variable (ok₀ : Conditions F S w cal A M τ n)
    (small : Binned.Small (graphOf a₀) (mass F A obs.hn (obs.hc z.x)) δ)
    (ge : η ≤ δ)
    {g₀ : RoughPin} {R : ℝ} {U : Force σ}
    (rel₁ : Seeds.reads (Seat.zero a₀) (obs.paths z.x) (project a₀.q t₁)
      (boxScaleP0 n v) y₁)

structure ValidPin (σ : ℝ) (P : GroupSystem n) (i l : Fin n) (v : ℝ) (g : RoughPin) : Prop where
  low : -1 ≤ g.1
  abs : |g.1| ≤ σ
  stamp : pin g.1 ∈ Icc 0 P.t₁
  err : dist (pre g).2 (history P (pin g.1) l - history P (pin g.1) i) ≤ 4*boxScaleP0 n v

lemma unshear (lb : -1 ≤ g₀.1)
    (h : ‖g₀.2-Restoration.segment P l i g₀.1‖ ≤ 2*boxScaleP0 n v) :
    dist (pre g₀).2 (history P (pin g₀.1) l - history P (pin g₀.1) i) ≤ 4*boxScaleP0 n v := by
  have m : Restoration.castPin g₀.1 (pre g₀).2 = g₀.2 := by simp [Restoration.castPin,pre]
  rw [dist_eq_norm]
  refine (TreeVolume.Kick.shear_gap g₀.1 _ _ lb).trans ?_
  rw [m]
  unfold Restoration.segment at h
  linarith only [h]

include z pay ht rel₁ out info in
lemma reading :
    ValidPin σ (obs.paths z.x) (a₀.turn.father j).val (a₀.turn.child j).val v
      (project a₀.q t₁ j,y₁.1 j) := by
  let τ₀ := project a₀.q t₁
  have prep := pay.opt.prep
  have m := Admission.domain_known (obs:=obs) (d:=d) (M:=M) (k:=k) (η:=η) (ε:=ε)
    (b:=b+1) (a₀:=a₀) info.len (FirstEquality.Known.const True)
  have a := Admission.eligible z.act.proper z.act.cut pay.eta prep.term prep.delta
    (fun x => (pay.survey.post x).1) m z.x t₁ ⟨trivial,z.ok,Admission.shift ht⟩
  have b : A.Tbar ≤ σ := info.len ▸ F.haT
  have c : A.Tbar ≤ 1 := b.trans F.hT
  have h := Successive.clock_range a.real c a₀.turn ∅ j
  rw [Successive.atEdge,ite_eq_right (fun e => out e.1)] at h
  have u : -1 ≤ τ₀ j := (neg_le_neg c).trans (a.low j)
  have y := a.real.physical_copy.nn
  refine ⟨u,abs_le.mpr ⟨(neg_le_neg b).trans (a.low j),h.2.trans a.real.ends⟩,
    ⟨le_max_right ..,max_le h.2 y⟩,unshear u ?_⟩
  have p : 0 < boxScaleP0 n v := boxScaleP0_pos (by linarith [a.real.size])
  change ‖y₁.1 j - TreeVolume.truth a₀.turn τ₀ (obs.paths z.x) j‖ ≤ _
  by_cases g : j.val ∈ a₀.q.order.forest.edgeSet
  · dsimp only [τ₀]
    rw [rel₁.kept j g,TreeVolume.datum,ite_eq_right (fun h => out h.1),sub_self,norm_zero]
    positivity
  exact TreeVolume.cell_near p (rel₁.free j g)

end
end CoulombR12.DoubleVisit
