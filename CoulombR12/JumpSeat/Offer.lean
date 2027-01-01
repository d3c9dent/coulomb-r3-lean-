import CoulombR12.JumpSeat.Bound
import CoulombR12.JumpSeat.Datum

/-! Cost and coverage of the separate marked edge for either high-peak stopping event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpSeat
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
open TreeVolume (Config)
open Specification (Seat)
open Admission (Eligible domain)
open PairTree (charge measurable_charge)
open Restriction (localCost)
variable {K : ℝ≥0∞} {μ : ℝ} {mask : X → Prop} {dateFn : ℝ → ℝ} (fm : Measurable dateFn)
    {bins : Volume.Shell a₀.q → Set (PhasePoint × RoughPin)}
    (me : ∀ L, MeasurableSet (bins L)) (mj : j ∈ internal a₀)
    {u : MeasurableSet (domain obs d M ε η k (b+1) a₀ mask)}
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)

open PinDensity (Reading nearby)
open JumpTest (Scale Event cap)
variable (sz : Scale A τ ξ μ ρ) (fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n)
    (room : PinDensity.Capacity F (nearby F S n) A.Tbar (cap cal w) M τ n)
    (light : PinDensity.Light w cal A τ n)
    (vp : 0 ≤ v) (margin : 2*ρ+6*τ+10*θ ≤ ξ+δ)

include info pay bills sz fees room light vp margin in
theorem separate (a₀ : Specification.Route w H) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) U ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → ¬paired a₀.q j →
        CrudeMark.large z j δ → Event F.base A τ ξ μ ρ z.e → z.done d M v b U := by
  by_cases a : ∃ (z : Entry obs ε η k a₀) (j : Ed a₀.q), AtMark z j ∧ ¬paired a₀.q j
  · obtain ⟨z,j,h,o⟩ := a
    have prep := pay.opt.prep
    have m := Admission.domain_known (obs:=obs) (d:=d) (M:=M) (k:=k) (η:=η) (ε:=ε)
      (b:=b+1) (a₀:=a₀) info.len (FirstEquality.Known.const True)
    have ell := Admission.eligible z.act.proper z.act.cut pay.eta prep.term prep.delta
      (fun x => (pay.survey.post x).1) m
    have ok := time z h o ell
    have me (L : Volume.Shell a₀.q) :
        MeasurableSet (region F S w cal A M τ ξ ρ v a₀ j L) := measurableSet_toMeasurable ..
    have pm : Measurable pin := by unfold pin;fun_prop
    obtain ⟨U,c,f⟩ := issue z h info pay pm me ell ok vp (bound z h o info sz room light margin)
    rw [mul_one] at c
    refine ⟨U,c,?_⟩
    intro y j₀ t _ r q
    have l := OtherEdge.single_label t.2.2 h.2.2.has
    rw [l] at t r
    refine f y t trivial r ?_
    intro L sh t' ht g rel
    exact subset_toMeasurable _ _ (reading y t o info pay bills ht sh rel sz fees q)
  obtain ⟨u,h⟩ := IntervalPool.idle pay a₀ θ
  exact ⟨{u},h.more bot_le,fun z j m p _ _ => (a ⟨z,j,m,p⟩).elim⟩

end
end CoulombR12.JumpSeat
