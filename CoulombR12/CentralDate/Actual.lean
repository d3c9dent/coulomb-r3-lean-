import CoulombR12.CentralDate.Request

/-! An ordinary edge can be forced into the fixed central band. Identify the tested edge on a tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CentralDate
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


open Dates (middle Valid admitted band centred domain)
open Specification (Route)
variable {B : VlasovBackground} {E : Finset (Sym2 (Fin n))} {i₀ : Sym2 (Fin n)}
    {f₀ : Sym2 (Fin n) → LocalEdge P}
    (empty : marks a₀ = ∅) (mj : j ∈ internal a₀)
    (rk : graphNullity (graphOf a₀).coe = 0) (main : label a₀.q j = name z.e)

lemma central {i : Sym2 (Fin n)} (m : i ∈ H.edgeSet) (v : i ∈ E)
    (off : ¬Marks.marked B A.ψ (f₀ i)) (c : centred B A (f₀ i))
    (x : t₁ ∈ admitted B A w f₀ H k b d M Z (request B A f₀ a₀ E) hn) :
    t₁ i ∈ Dates.band (f₀ i) M := by
  have y := x.1 i m
  rw [Dates.choices,ite_eq_right off] at y
  have l := y.1.2
  have p : Dates.precise B A w.p (f₀ i) (i ∈ (request B A f₀ a₀ E).prescribed) :=
    ⟨c,Or.inl v⟩
  rw [ite_eq_left p] at l
  exact l

include empty z mj in
lemma clear :
    ¬tagged a₀.F a₀.q j ∧ ¬paired a₀.q j ∧
    ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc z.x) (label a₀.q j)) := by
  have x := IntervalPermit.unmarked z.co empty j mj
  exact ⟨x.1,x.2,mt (z.co.dist _ (mem_label a₀.span j)).mp x.1⟩

include empty z in
lemma plain (j : Ed a₀.q) : Plain a₀ j :=
  fun i l _ => IntervalPermit.unmarked z.co empty i l

include rk z in
lemma kept : ∃ j ∈ internal a₀, label a₀.q j = name z.e := by
  obtain ⟨i,a⟩ := WindowTest.kept_core (a:=a₀) rk z.st.mem
  exact ⟨i.val,(Chords.inside_mem _).mpr i.property,a⟩

include empty mj main in
lemma alarm :
    ¬Marks.marked F.base A.ψ z.e ∧ Isolated F.base z.e A.ε ∧
    Marks.noMark z.e σ A.Tbar A.A A.ψ (cell σ F.base.L0) (obs.paths z.x).t₁ := by
  have m := (clear z empty mj).2.2
  rw [main,name,labels_inverse] at m
  exact z.st.alarm.resolve_left (fun q => m q.1)

end
end CoulombR12.CentralDate
