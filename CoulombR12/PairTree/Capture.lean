import CoulombR12.PairTree.Roles

/-! A measurable test depending on the root and its one distinguished incident edge. -/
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

def charge (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (j : Ed a₀.q) (δ : ℝ) (bins : Volume.Shell a₀.q → Set (PhasePoint × RoughPin))
    (L : Volume.Shell a₀.q) :=
  bill (a₀:=a₀) j (bins L) (amount (a₀:=a₀) F A j δ L)

include me in
lemma measurable_charge (F : FlowData a σ) (A : Graph.Settings) (j : Ed a₀.q)
    (δ : ℝ) (L : Volume.Shell a₀.q) :
    Measurable (charge F A a₀ j δ bins L) := bill_meas (a₀:=a₀) j (me L) _

include mj in
lemma charge_eq (p : Config (Ed a₀.q)) (h : (p.2,p.1 j) ∈ bins L) :
    charge F A a₀ j δ bins L (Seeds.extend (internal a₀) (read (internal a₀) p)) =
      amount (a₀:=a₀) F A j δ L := by
  unfold charge bill
  rw [indicator_of_mem]
  simpa [Seeds.read,Seeds.extend,updateFinset_def,mj] using h

include atM pay sub acc rest in
theorem capture :
    (Admission.trial obs a₀ false u (U:=charge F A a₀ j δ bins)
      (measurable_charge me F A j δ)).Captures obs d M v k b z.x 1 := by
  have reg := (pay.survey.post z.x).1
  have take (t : Pins.Times n)
      (e : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free) :
      (z.x,t) ∈ domain obs d M ε η k (b+1) a₀ (fun _ => True) :=
    ⟨trivial,z.ok,Admission.shift e⟩
  refine ⟨a₀.free,rfl,Admission.request a₀ z.ok.2.2.1,?_⟩
  refine Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    reg.toSchedule (fun t e => ⟨(z.x,t),take t e,rfl⟩)
    (fun t e => (acc _ _ (take t e)).real) ?_
  intro t e L sh y r
  have h := MarkCost.omit_one (B:=F.base) (L₁:=L) (A:=A) atM.2.2.has
    (obs.first z.x).setup.size sh (B₀:=1) (W₂:=power n (-δ)) (by rw [mul_one];exact rest)
  exact h.trans_eq (charge_eq (δ:=δ) (F:=F) (A:=A) (bins:=bins) (L:=L)
    (Finset.mem_filter.mp atM.2.2.has).1 (pack (project a₀.q t) y) (sub L sh t e y r)).symm

end
end CoulombR12.PairTree
