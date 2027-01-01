import CoulombR12.JumpSeat.Alarm

/-! The remaining separate C1 event has the tree target cost, without a neighbour gain. -/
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
    (vp : 0 ≤ v)
variable (major : CrudeMark.Major cal A τ n)
    (tp : 0 < τ) (tiny : ForceGap.price A τ ≤ 1/12)
    (save : 7*τ+10*θ ≤ A.ψ) (pos : 0 ≤ θ)

include ep caps info pay bills fees room light vp major tp tiny pos save in
theorem first_alarm (a₀ : Specification.Route w H) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) U ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → CrudeMark.Short z j → ¬paired a₀.q j →
        z.done d M v b U := by
  have p := A.pp
  have sc : Scale A τ (100*A.ψ-τ) A.ψ (A.ψ+τ) := by
    refine ⟨tp,by linarith,p.le,by linarith,tiny,by linarith,?_⟩
    unfold ForceGap.price at tiny
    linarith
  obtain ⟨U,c,f⟩ := separate info pay bills sc fees room light vp
    (δ:=0) (θ:=θ) (by linarith) a₀
  refine ⟨U,c,?_⟩
  intro z j m h o
  refine f z j m o ?_ (short z m info pay major tp save pos h)
  rw [CrudeMark.large,neg_zero,FirstEquality.power_zero]
  exact PairTree.rest_one ep caps z m.1 (PairTree.named z m)

end
end CoulombR12.JumpSeat
