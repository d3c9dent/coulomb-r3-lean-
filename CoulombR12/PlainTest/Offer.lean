import CoulombR12.PlainTest.Frame

/-! A shell can use any measurable majorant of its actual readings, with no cost for changing the auxiliary marked shell. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainTest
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
variable {h ν : ℝ} (bd : Bounds F S w cal A M τ n)
    (enough : 1 ≤ b) (vp : 0 ≤ v)
    (qp : 0 < q) (hp : 0 < h)
    (speed : z.e.initialScale ∈ Icc q (2*q)) (high : primary z.e ∈ Icc h (2*h))
    (big : (obs.paths z.x).N^ξ ≤ primary z.e) (peak : 5*τ ≤ ξ)
    (iso : Isolated F.base z.e A.ε)

def lift (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (v : ℝ)
    (a₀ : Route w H) (j : Ed a₀.q) (E : Set (PhasePoint × RoughPin)) :=
  toMeasurable (volume.prod (Volume.ordinaryLaw w F.base A v a₀.q j)) E

include z empty mj in
lemma same (L : Volume.Shell a₀.q) :
    (volume.prod (laws w cal A v L a₀.F j)) (lift F w A v a₀ j bins) =
      (volume.prod (laws w cal A v L a₀.F j)) bins := by
  have h := clear z empty mj
  rw [Volume.price_eq _ _ _ _ _ _ _ h.2.1,ite_eq_right h.1,one_smul,lift,
    measure_toMeasurable]

def Local (cal : Calibration F.base)
    (d M τ ξ δ q h : ℝ) (z : Entry obs ε η k a₀) (E : Set (PhasePoint × RoughPin)) :=
  graphNullity (graphOf a₀).coe = 0 ∧
    z.e.initialScale ∈ Icc q (2*q) ∧ primary z.e ∈ Icc h (2*h) ∧
    (obs.paths z.x).N^ξ ≤ primary z.e ∧
    (∃ j, label a₀.q j = name z.e ∧ CrudeMark.large z j δ) ∧
    ∀ y, Frame F S w cal A Λ d M τ q h z.e y → y ∈ E

include info pay bills bd empty vp enough qp hp peak in
theorem issue (cost : ∀ z : Entry obs ε η k a₀, ∀ j ∈ internal a₀,
      graphNullity (graphOf a₀).coe = 0 → label a₀.q j = name z.e →
      Fits a₀ j F cal A θ v (PlainPrice.bill n q ξ τ δ) (power n (-(2*τ))) bins) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b
        (PlainTree.fee w F A k η * power n (-(2*τ))) U ∧
      ∀ z : Entry obs ε η k a₀,
        Local cal d M τ ξ δ q h z bins → z.done d M v b U := by
  let P₀ (z : Entry obs ε η k a₀) := Local cal d M τ ξ δ q h z bins
  suffices p : ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b
        (PlainTree.fee w F A k η * power n (-(2*τ))) U ∧
      ∀ z : Entry obs ε η k a₀, graphNullity (graphOf a₀).coe = 0 → P₀ z → z.done d M v b U by
    obtain ⟨U,c,p⟩ := p
    exact ⟨U,c,fun y h => p y h.1 h⟩
  apply PlainTree.offer info pay empty vp enough P₀
  rintro j mj ⟨z,g,u⟩
  refine ⟨lift F w A v a₀ j bins,PlainPrice.bill n q ξ τ δ,measurableSet_toMeasurable ..,?_,?_⟩
  · intro L
    rw [same z empty mj]
    exact cost z j mj g.1 u L
  rintro x ⟨rk,s,t,l,⟨i,o,r⟩,inside⟩ main
  obtain rfl := TreeVolume.label_injective a₀.q (o.trans main.symm)
  have iso := (CentralDate.alarm x empty mj main).2.1
  have low := PlainPrice.below (pay.survey.post x.x).1 bd.conv iso s.2 qp l
    (by linarith [bd.fee.slow])
  refine ⟨PlainTree.cost x empty mj main
    (PlainPrice.floor_pos (zero_lt_one.trans_le info.sizes.nn) qp) low r,?_⟩
  intro t' ht y p
  exact subset_toMeasurable _ _ (inside _ (frame x info pay bills empty mj rk main ht p
    bd qp hp s t l peak iso))

end
end CoulombR12.PlainTest
