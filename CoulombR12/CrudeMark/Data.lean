import CoulombR12.ForceGap.Compare

/-! Represent the actual time and phase readings together with the edge shell. -/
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

def within (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M τ N : ℝ) :=
  ∀ q : ℝ, 0 < q →
    let X := ForceGap.flight F.base w * wide N (100*A.ψ/2+τ) q
    Returns.growth F.toDensity * (X+X+cal.C*(1+M)*Passages.radius N q) ≤
      wide N (price A τ) q

include info pay ht sh rel in
lemma data :
    Data F w cal A Λ β d M ε D Z v k (b+1) a₀.i (J₁ ∩ Initial.inner F S n)
      a₀.q a₀.mode false 0 a₀.F a₀.S a₀.turn a₀.origin ∅ L (project a₀.q t₁) y₁
        (obs.paths z.x) obs.hn (obs.hc z.x) := by
  have p := pay.opt.prep
  have g := Admission.sample p.term p.delta (fun x => (pay.survey.post x).1) z.ok
  have h := Admission.real z.co z.act.cut g z.ok.2.2.1 (Admission.shift ht)
  refine ⟨h,(fun _ m => (Set.notMem_empty _ m).elim),rel,sh,
    Measured.restrict_band h rfl (Admission.shift ht) (fun _ _ _ => rfl),?_⟩
  rw [obs.initial]
  exact info.init _

include atM sh in
lemma speed : L.speed j ≤ z.e.initialScale := by
  have p := (sh _ (PairTree.tag z atM)).1.1
  rwa [IntervalCapture.see (PairTree.named z atM)] at p

include atM in
lemma parent (y₀ : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x) v₂ (boxScaleP0 n v) y₂) : y₂.2 = history (obs.paths z.x) 0 z.e.left :=
  by
    exact (PairTree.root z atM.1 (ρ:=0) (v₁:=v₂) (v:=v) (y₁:=y₂) y₀).trans
      (by rw [pin,max_self])

end
end CoulombR12.CrudeMark
