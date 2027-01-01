import CoulombR12.TwinTree.Capture

/-! The neighbour's time and relative state are known up to the fixed orientation of the kept edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwinTree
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

variable (slot : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
    (single F A a₀ obs.hn (obs.hc z.x) j₂))
    (vel : z.e.initialScale ∈ Icc q (2*q))
    (viewed : Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t₁ j)))
      (obs.paths z.x) (project a₀.q t₁) (boxScaleP0 n v) y₁)

def exactPhase (f : LocalEdge P) (t : ℝ) :=
  history P (pin t) f.right - history P (pin t) f.left
def own (f : LocalEdge P) (t : ℝ) : PhasePoint × RoughPin :=
  (history P (pin t) f.left,t,Restoration.castPin t (exactPhase f t))

include z empty pair viewed in
lemma relative :
    (pre (project a₀.q t₁ j₂,y₁.1 j₂)).2 =
      history (obs.paths z.x) (pin (project a₀.q t₁ j₂)) (a₀.turn.child j₂).val -
      history (obs.paths z.x) (pin (project a₀.q t₁ j₂)) (a₀.turn.father j₂).val := by
  have out := (clear z empty pair.ml).2.1
  rw [viewed.kept j₂ (IntervalTree.forest pair.ml pair.tree),TreeVolume.datum,ite_eq_right
    (fun h => out h.1),TreeVolume.truth,Restoration.segment,TreeVolume.pre_cast]

include z info pay bills empty pair slot in
lemma neighbor :
    Pin F S w cal A Λ d M τ g₁.initialScale g₁ (own g₁ (project a₀.q t₁ j₂)) := by
  have a := pay.opt.prep
  have sample := Admission.sample a.term a.delta (fun x => (pay.survey.post x).1) z.ok
  have c := bills (obs.first z.x) (obs.good z.x).start a.delta a.term
  have t := Dates.reading (pay.survey.post z.x).1 slot (mem_label a₀.span j₂)
    (fun a => (clear z empty pair.ml).2.2 a.1)
  have eq : labels obs.hn (obs.hc z.x) (label a₀.q j₂) = g₁ := by rw [pair.next,name,labels_inverse]
  rw [eq] at t
  have l := info.ready.bounds sample _ _ g₁.property.2.2 _
    (show pin (project a₀.q t₁ j₂) ∈ Icc 0 (obs.paths z.x).t₁ from
      ⟨le_max_right ..,max_le t.time.2 (obs.first z.x).pos.le⟩)
  have gp := sample.data.setup.pos g₁
  refine ⟨sample.data,Restore.actual sample,c,(fun i => by rw [obs.initial];exact (info.init _ _).2),
    pair.iso,gp,⟨le_rfl,by linarith⟩,t.time,t.point,l,rfl,?_⟩
  simp only [own,TreeVolume.pre_cast,exactPhase]

include z info pay bills empty pair slot viewed in
lemma speed :
    ‖(y₁.1 j₂).2‖ ≤ JumpTest.cap cal w * g₁.initialScale := by
  have r := (neighbor z info pay bills empty pair slot).cap
  simp only [own,TreeVolume.pre_cast,exactPhase,Prod.snd_sub] at r
  have eq := relative z empty pair viewed
  change ‖(pre (project a₀.q t₁ j₂,y₁.1 j₂)).2.2‖ ≤ _
  rw [eq,Prod.snd_sub]
  rcases Sym2.eq_iff.mp ((RepeatPins.names a₀ j₂).symm.trans pair.next) with a|a
  · rw [a.1,a.2,norm_sub_rev];exact r
  rw [a.1,a.2];exact r

end
end CoulombR12.TwinTree
