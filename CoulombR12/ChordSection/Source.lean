import CoulombR12.ChordSection.Information

/-! Every fiber still contains the actual stopped orbit and its unmodified initial data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordSection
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
    {x₁ : X} {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {p p' : PhasePoint} {q : RoughPin} {f f' g g' : Ed a₀.q → RoughPin}
open FirstEquality (Known fixed_label)
open IntervalRemaining (Sparse)
open Admission (witnesses extract origin Sources Eligible domain)
open Monitor (α₀)
variable (len : a = A.Tbar)

variable (r₀ : Info obs cal d M ε v η χ k b J₀ J₁)
    (off : Plain a₀ h.slot.val) (cut : a₀.cut = none)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (sz : (internal a₀).card ≤ J₀)
    (acc : Eligible obs cal d M ε k b a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η χ k b h)

include r₀ off acc inside in
lemma source (ξ : Sources a₀) (m : ξ ∈ witnesses obs a₀ v T₁ L)
    (e : extract a₀ ξ = read (internal a₀) (g,z₁)) :
    ∃ x : X, ∃ f : Ed a₀.q → RoughPin,
      Path obs cal d M ε v η χ k b J₁ h L x f z₁ ∧
      (∀ i ∈ internal a₀, f i = g i) ∧
      ∀ y, origin a₀ y ξ = history (obs.paths x) 0 y := by
  rcases ξ with ⟨q₁,q,z⟩
  obtain ⟨⟨⟨x,t⟩,⟨ht,sh⟩,rfl⟩,c⟩ := m
  have zz : z = z₁ := congrArg Prod.fst e
  subst z
  obtain ⟨teq,_,h₀⟩ := Admission.data c sh (acc x t ht) (r₀.init x)
  obtain ⟨sp,ad,dates⟩ := inside ht
  refine ⟨x,q,⟨h₀,ad.2.1,sp,?_⟩,fun i m => congrFun (congrArg Prod.snd e) ⟨i,m⟩,
    fun y => ?_⟩
  · intro j mj ne
    have edge := FirstEquality.mem_label a₀.span j
    have r := acc x t ht
    have j₁ : (q j).1 = t (label a₀.q j) := congrFun teq j
    rw [j₁]
    exact ⟨a₀.free,Dates.reading r.sample.data dates edge
      (fun a => (off j mj ne).1 ((r.compat.dist _ edge).mp a.1))⟩
  rw [obs.initial]
  rfl

include r₀ off acc inside in
lemma single (ξ : Sources a₀) (m : ξ ∈ witnesses obs a₀ v T₁ L)
    (e : extract a₀ ξ = read (internal a₀) (g,z₁))
    (hp : p ∈ closedBall (origin a₀ (a₀.turn.father h.slot.val) ξ) (boxScaleP0 n v)) :
    Interior.Live F w cal A Λ β d M ε D Z v k b J₁ a₀ false L
      (a₀.turn.father h.slot.val) p g z₁ := by
  obtain ⟨x,f,t,z,a⟩ := source r₀ off acc inside ξ m e
  exact ⟨obs.paths x,obs.hn,obs.hc x,f,t.data,z,by rwa [←a]⟩

include r₀ off acc inside in
lemma both (ξ : Sources a₀) (m : ξ ∈ witnesses obs a₀ v T₁ L)
    (e : extract a₀ ξ = read (internal a₀) (g,z₁)) {p : PhasePoint × PhasePoint}
    (hp : AnchorMeasure.Near v n p (origin a₀ (a₀.turn.father h.slot.val) ξ)
      (origin a₀ (a₀.turn.child h.slot.val) ξ)) :
    AnchorMeasure.Both F w cal A Λ β d M ε D Z v k b J₁ a₀ false L h.slot.val p g z₁ := by
  obtain ⟨x,f,t,z,a⟩ := source r₀ off acc inside ξ m e
  exact ⟨obs.paths x,obs.hn,obs.hc x,f,t.data,z,by rw [←a]; exact hp.1,by rw [←a]; exact hp.2⟩

end
end CoulombR12.ChordSection
