import CoulombR12.CrudeMark.Neighbor

/-! The self threshold with a gain on any other edge and the remaining alternatives. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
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
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

variable (fit : within F w cal A M τ n)
    (tp : 0 < τ) (cap : Capacity F w cal A M τ n (J₁ ∩ Initial.inner F S n))
    (lg : Light F w cal A τ n) (vp : 0 ≤ v)
    (margin : 100*A.ψ+6*τ+10*θ ≤ ξ+δ)

variable (sum : Major cal A τ n) (small : 4*w.p.nu < 100*A.ψ-τ)
    (freed : 7*τ+10*θ ≤ A.ψ)

include pay info vp bills tp cap fit lg sum small freed in
theorem high (a₀ : Specification.Route w H) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) U ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → Spike z → large z j A.ψ →
        z.done d M v b U := by
  obtain ⟨U,c,f⟩ := offer info pay bills fit tp cap lg vp a₀
    (show 100*A.ψ+6*τ+10*θ ≤ 100*A.ψ-τ+A.ψ by linarith)
  refine ⟨U,c,fun y j m h r => f y j m (separate_spike y m pay sum h small) r (Or.inr ?_)⟩
  have l := spike y m pay sum h
  rw [(obs.first y.x).setup.size] at l
  exact l

include atM ep caps in
theorem low (l : η < δ) (miss : ¬large z j δ) :
    Marks.low z.e σ A.Tbar A.A δ := by
  intro f adj
  by_contra! u
  have tr := obs.first z.x
  rw [←(Marks.wt_cont tr.setup.h0 (show 0 < σ from F.base.hT) A.tp A.ap tr.setup.n₃ f).2] at u
  exact miss (PairTree.neighbor_rebate ep caps z atM.1 (PairTree.named z atM) l ⟨f,adj,u.le⟩)

def Return (z : Entry obs ε η k a₀) (ν : ℝ) :=
  (obs.paths z.x).N^(2*ν) ≤ primary z.e ∧
    (obs.paths z.x).N^(-3*ν/2) ≤ secondary z.e (cell σ F.base.L0)

def Short (z : Entry obs ε η k a₀) (j : Ed a₀.q) :=
  Spike z ∧ ¬large z j A.ψ ∧ Marks.low z.e σ A.Tbar A.A A.ψ

def Missing (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), ∃ V : Set (Test a₀),
    Issued obs M ε Z v C θ η k b L V ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j →
        ((Short z j ∧ ¬paired a₀.q j) ∨ ∃ ν ∈ Λ, Return z ν) → z.done d M v b V

def fee (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings) (k : ℕ) (η : ℝ) :=
  total w F A k η + limit w F.base A k η

lemma finite (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings) (k : ℕ) (η : ℝ) :
    fee w F A k η ≠ ⊤ := by unfold fee total limit;finiteness

end
end CoulombR12.CrudeMark
