import CoulombR12.IntervalChord.Payment

/-! A single admissible test suffices for each possible distinguished ordinary or marked edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChord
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {r M₀ : ℕ} {θ V : ℝ} {p₀ : LocalTestParams}
open Reduction (lim)
open IntervalMarks (allowance)
open IntervalRemaining (Slow)
open IntervalPermit (Entry)
open IntervalPool (limit)
open IntervalPrice (region charge)
open Admission (witnesses extract origin Sources Eligible)
open ChordSection (Info restricted zone)
open CoulombR12.Tree (μ₁)
open Monitor (α₀)
open Seeds (Test)
open Allocation (Issued)
open Selection (decode)
open VelocityTest (name)
variable (fr : IntervalCost.Frame F S w cal A Λ β d M ε D Z c d₁ D₁ v C θ η τ k b m r M₀ J₁ obs p₀)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (cash : ChordSection.fee F w cal A n ≤ power n (p₀.nu/4))
    (c₀ : Entry obs ε η k a₀ p₀ V)
    (slow : Slow c₀ μ₁ α₀ h.slot.val)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

open TreeVolume (project pack Config)
open IntervalEvent (installment)
variable {G₀ : Volume.Shell a₀.q → Set (Inner (internal a₀))}
    (mg : ∀ L, MeasurableSet (G₀ L))
    (sub : ∀ L, extract a₀ '' allowed obs cal v T₁ p₀ V a₀ h.slot.val L ⊆ G₀ L)
    (incl : zone obs d M ε η μ₁ k (b+1) h ⊆ T₁)

include fr slow acc mg sub incl in
lemma capture :
    (Admission.trial obs a₀ false u (U:=upper w cal A p₀ V a₀ h.slot.val G₀)
      (measurable_upper mg cal A p₀ V h.slot.val)).Captures obs d M v k b c₀.x
        (ENNReal.ofReal (installment A p₀ c₀.s c₀.t c₀.f)) := by
  have reg := (fr.pay.survey.post c₀.x).1
  have take (t : Pins.Times n)
      (e : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc c₀.x) H a₀.free) :
      (c₀.x,t) ∈ T₁ := by
    have z := slow.sparse
    rw [←slow.name_eq] at z
    exact incl ⟨z,c₀.ready,Admission.shift e⟩
  refine ⟨a₀.free,rfl,Admission.request a₀ c₀.ready.2.2.1,?_⟩
  exact Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    reg.toSchedule (fun t e => ⟨(c₀.x,t),take t e,rfl⟩)
    (fun t e => (acc _ _ (take t e)).real)
    (fun t e _ sh z rel => pays fr c₀ slow acc sub (take t e) sh z rel)

include fr info box cash slow in
theorem issued :
    ∃ V₁ : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) V₁ ∧
      ∀ z : Entry obs ε η k a₀ p₀ V, Slow z μ₁ α₀ h.slot.val → z.paid d M v b V₁ := by
  have prep := fr.pay.opt.prep
  have reg := fun x => (fr.pay.survey.post x).1
  have me := ChordSection.measurable (obs:=obs) (d:=d) (M:=M) (ε:=ε) (η:=η) (χ:=μ₁)
    (k:=k) (b:=b+1) fr.len h
  have ok := Admission.eligible c₀.co.proper slow.default fr.pay.eta prep.term prep.delta reg me
  choose G mg sub cost using column fr info box cash c₀ slow ok Set.Subset.rfl
  let z := upper w cal A p₀ V a₀ h.slot.val G
  have mz : ∀ L, Measurable (z L) := measurable_upper mg cal A p₀ V h.slot.val
  let t := Admission.trial obs a₀ false me (U:=z) mz
  refine ⟨{t},Allocation.issue fr.pay (Admission.valid ok mz) ?_,fun u a =>
    ⟨t,rfl,capture fr u a ok mg sub Set.Subset.rfl⟩⟩
  intro p e
  let L := decode p a₀.q a₀.F e
  change Restriction.localCost (laws w cal A v L a₀.F) (internal a₀) (z L) ≤
    limit w F.base A k η * Seeds.target θ v a₀
  unfold z upper
  rw [Interior.expense (mg L),mul_comm _ (power n _),mul_assoc]
  exact cost L

end
end CoulombR12.IntervalChord
