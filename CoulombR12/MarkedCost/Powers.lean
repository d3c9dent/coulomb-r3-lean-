import CoulombR12.MarkedCost.Grid

/-! The height rebate pays for the return radius, the external tolerance, and all scale choices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkedCost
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

open JumpTest (Scale Event)
open PinDensity (nearby scaleP)
open BlockVolume (Index date date_mem)
open BlockCost (Band Price step expense due launchSet)
variable {h μ : ℝ}
variable {ν : ℝ}
open CrudeMark (large Return Short)
open FirstEquality (power_zero)

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (θ v η τ : ℝ) : Prop where
  pos : 0 ≤ θ
  vp : 0 ≤ v
  ep : 0 < η
  eta : η < A.ψ
  caps : 4*w.α < min A.κ (10*A.a)
  tp : 0 < τ
  tiny : 50*A.ψ+3*τ ≤ 1/12
  save : 7*τ+10*θ ≤ A.ψ
  spare : 10*θ+24*v*w.g ≤ 39*A.ψ
  gain : 6*τ+10*θ ≤ 4*Scales.levels w w.g
  levels : ∀ ν ∈ Λ, 0 < ν ∧ ν ≤ A.ψ ∧ 2*η+12*τ+10*θ ≤ ν/2

def width (A : Graph.Settings) (η τ ν : ℝ) (i : ℕ) :=
  max (3*ν/4) (external A η i/2+τ)+τ

variable (terms : Terms w A Λ θ v η τ) (hv : ν ∈ Λ)
include terms
lemma Terms.small : ForceGap.price A τ ≤ 1/12 := by
  unfold ForceGap.price
  linarith [terms.tiny,terms.tp]

include hv in
lemma Terms.room (i : ℕ) :
    Scale A τ (2*ν) (external A η i) (width A η τ ν i) ∧
    width A η τ ν i+τ ≤ 1/12 ∧
    2*width A η τ ν i + 8*τ+10*θ ≤ 2*ν+rebate η i ∧
    3*ν/4+τ ≤ width A η τ ν i := by
  obtain ⟨vp,vu,l⟩ := terms.levels ν hv
  obtain ⟨x,y,z,t⟩ := step (A:=A) terms.ep i
  have tp := terms.tp
  have ep := terms.ep
  have q := terms.pos
  have sm := terms.tiny
  unfold width
  refine ⟨⟨tp,by linarith,y,z,terms.small,?_,?_⟩,?_,?_,?_⟩
  · linarith [le_max_right (3*ν/4) (external A η i/2+τ)]
  · rcases le_total (3*ν/4) (external A η i/2+τ) with e|e
    · rw [max_eq_right e];linarith
    rw [max_eq_left e];linarith
  · cases le_total (3*ν/4) (external A η i/2+τ) with
    | inl e => rw [max_eq_right e];linarith
    | inr e => rw [max_eq_left e];linarith
  · rcases le_total (3*ν/4) (external A η i/2+τ) with e|e
    · rw [max_eq_right e];linarith
    rw [max_eq_left e];linarith
  exact add_le_add_left (le_max_left ..) _

end
end CoulombR12.MarkedCost
