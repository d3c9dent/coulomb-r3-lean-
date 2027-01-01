import CoulombR12.PlainTree.Time

/-! Transfer a one-edge bill under the singleton prescription. The inverse weight and all other edge discounts multiply. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainTree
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

def Hit (z : Entry obs ε η k a₀) (j : Ed a₀.q)
    (bins : Set (PhasePoint × RoughPin)) (d M v : ℝ) (b : ℕ) :=
  ∀ t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
      (single F A a₀ obs.hn (obs.hc z.x) j),
    ∀ y, Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t j))) (obs.paths z.x)
      (project a₀.q t) (boxScaleP0 n v) y →
        (y.2,(project a₀.q t j,y.1 j)) ∈ bins

def debit (z : Entry obs ε η k a₀) (K : ℝ≥0∞) :=
  Restriction.corrected F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc z.x) ≤ K

include empty mj main in
lemma cost {r : ℝ} (rp : 0 < r)
    (lo : r ≤ Marks.weight z.e σ A.Tbar A.A) (rest : CrudeMark.large z j δ) :
    debit z (ENNReal.ofReal r⁻¹ * power n (-δ)) := by
  rw [debit,Restriction.corrected,←Finset.mul_prod_erase _ _ mj,ite_eq_right (clear z empty mj).1,
    IntervalCapture.see (hn:=obs.hn) (hc:=obs.hc z.x) main]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ rp lo)) rest

include empty pay me mj acc in
theorem capture (enough : 1 ≤ b) (take : mask z.x) (price : debit z K)
    (sub : Hit z j bins d M v b) :
    (JumpSeat.trial obs a₀ mj mpin u (U:=fun _ => bill (a₀:=a₀) j bins K)
      (fun _ => bill_meas j me K)).Captures obs d M v k b z.x 1 := by
  have reg := (pay.survey.post z.x).1
  have ok := time empty mj acc
  have f := fun (_ : Volume.Shell a₀.q) => bill_meas (a₀:=a₀) j me K
  have valid (t : Pins.Times n)
      (e : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
        (single F A a₀ obs.hn (obs.hc z.x) j)) :
      (z.x,t) ∈ domain obs d M ε η k (b+1) a₀ mask :=
    ⟨take,z.ok,Admission.shift (CentralDate.free z e)⟩
  refine ⟨_,rfl,CentralDate.legal z empty mj enough,?_⟩
  refine Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    reg.toSchedule (fun t e => ⟨(z.x,t),valid t e,rfl⟩)
    (fun t e => (JumpSeat.accepted z mpin mj acc ok f (valid t e)).real) ?_
  intro t e L sh y r
  let p := pack (project a₀.q t) y
  change _ ≤ bill (a₀:=a₀) j bins K (Seeds.extend (internal a₀) (read (internal a₀) p))
  rw [mul_one,bill,indicator_of_mem]
  · exact price
  simpa [Seeds.read,Seeds.extend,updateFinset_def,mj,p,TreeVolume.pack] using sub t e y r

end
end CoulombR12.PlainTree
