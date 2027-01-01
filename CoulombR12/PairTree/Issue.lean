import CoulombR12.PairTree.Capture

/-! The local price yields an issued test shared by every path with the same root label. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTree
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
variable (z : Entry obs ε η k a₀) (rk : graphNullity (graphOf a₀).coe = 0)
    (main : label a₀.q j = name z.e)
    (atM : AtMark z j) {i₀ : Sym2 (Fin n)}

open Restriction (localCost)
open TreeVolume (Config pack)
variable {B₀ K : ℝ≥0∞} {J₀ : ℕ} {E : Set (PhasePoint × RoughPin)}
    (abo : Volume.OrdinaryFees w F.base A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (mj : j ∈ internal a₀) (pl : Plain a₀ j)
open TreeVolume (project phaseDiff)
open IntervalPrice (view)
open IntervalTree (seat)
open Marks (start)
variable (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pair : paired a₀.q j)
    (rel : Seeds.reads (seat a₀ ρ) (obs.paths z.x) v₁ (boxScaleP0 n v) y₁)
open Admission (Eligible domain trial)
open Selection (decode)
variable (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
  {bins : Volume.Shell a₀.q → Set (PhasePoint × RoughPin)}
  (me : ∀ L, MeasurableSet (bins L))
  {u : MeasurableSet (domain obs d M ε η k (b+1) a₀ (fun _ => True))}
  (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
  (sub : ∀ L : Volume.Shell a₀.q, Volume.OnShell L a₀.F obs.hn (obs.hc z.x) →
    ∀ t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free,
      ∀ y, Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
        (project a₀.q t) (boxScaleP0 n v) y →
          (y.2,(project a₀.q t j,y.1 j)) ∈ bins L)
  (rest : MarkCost.rest F.base A a₀ j obs.hn (obs.hc z.x) ≤ power n (-δ))

def Hit (z : Entry obs ε η k a₀) (j : Ed a₀.q)
    (bins : Volume.Shell a₀.q → Set (PhasePoint × RoughPin)) (d M v : ℝ) (b : ℕ) :=
  ∀ L : Volume.Shell a₀.q, Volume.OnShell L a₀.F obs.hn (obs.hc z.x) →
    ∀ t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free,
      ∀ y, Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
        (project a₀.q t) (boxScaleP0 n v) y →
          (y.2,(project a₀.q t j,y.1 j)) ∈ bins L

include info pay atM me vp in
theorem issue (cost : ∀ L : Volume.Shell a₀.q, amount (a₀:=a₀) F A j δ L *
    (volume.prod (laws w cal A v L a₀.F j)) (bins L) ≤ K * Seeds.target θ v a₀) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η * K) U ∧
      ∀ y : Entry obs ε η k a₀, AtMark y j →
        MarkCost.rest F.base A a₀ j obs.hn (obs.hc y.x) ≤ power n (-δ) →
          Hit y j bins d M v b → y.done d M v b U := by
  have prep := pay.opt.prep
  have m := Admission.domain_known (obs:=obs) (d:=d) (M:=M) (k:=k) (η:=η) (ε:=ε)
    (b:=b+1) (a₀:=a₀) info.len (FirstEquality.Known.const True)
  have ok := Admission.eligible z.act.proper z.act.cut pay.eta prep.term prep.delta
    (fun x => (pay.survey.post x).1) m
  have f := measurable_charge me F A j δ
  let t := Admission.trial obs a₀ false m (U:=charge F A a₀ j δ bins) f
  refine ⟨{t},Allocation.issue pay (Admission.valid ok f) ?_,fun y a r hit =>
    ⟨t,rfl,capture y a pay me ok hit r⟩⟩
  intro p e
  let L := decode p a₀.q a₀.F e
  change localCost (laws w cal A v L a₀.F) (internal a₀) (charge F A a₀ j δ bins L) ≤
    limit w F.base A k η * K * Seeds.target θ v a₀
  rw [mul_assoc]
  exact (integrate info.ready.fees vp info.ready.hi (Seeds.size z.act.small)
    (Finset.mem_filter.mp atM.2.2.has).1 atM.2.2.only cal L (me L) _).trans (mul_le_mul_right (cost L) _)

end
end CoulombR12.PairTree
