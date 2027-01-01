import CoulombR12.MarkedCost.One

/-! Finite union over all stopping levels and all external bands, including the short incoming branch. -/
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

variable (terms : Terms w A Λ θ v η τ) (bd : Bounds F S w cal A M τ n) (hv : ν ∈ Λ)

def charge (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings)
    (Λ : Finset ℝ) (k : ℕ) (η : ℝ) :=
  (Fintype.card (↥Λ × Width A η):ℝ≥0∞) * rate w F A k η

include info terms pay bd in
theorem returns (a₀ : Specification.Route w H) :
    ∃ V : Set (Test a₀), Issued obs M ε Z v C θ η k b (charge w F A Λ k η) V ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j →
        (∃ ν ∈ Λ, Return z ν) → z.done d M v b V := by
  choose U c f using fun i : ↥Λ × Width A η => one info pay terms bd i.1.property a₀ i.2
  refine ⟨⋃ i, U i,Allocation.sum c (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rfl),?_⟩
  rintro z j h ⟨ν,g,l⟩
  obtain ⟨i,x,y⟩ := select terms.ep terms.caps z h pay
  let t : ↥Λ × Width A η := (⟨ν,g⟩,i)
  exact z.extend (f t z j h l x y) (subset_iUnion U t)

include info terms pay bd in
theorem remaining :
    CrudeMark.Missing obs d M ε θ v η C k b (limit w F.base A k η + charge w F A Λ k η) := by
  intro H a₀
  obtain ⟨U,c,f⟩ := JumpSeat.first_alarm terms.ep terms.caps info pay bd.bills bd.fees
    bd.room bd.light terms.vp bd.major terms.tp terms.small terms.save terms.pos a₀
  obtain ⟨V,p,t⟩ := returns info pay terms bd a₀
  refine ⟨U ∪ V,IntervalPool.join c p,?_⟩
  intro z j a h
  rcases h with ⟨s,o⟩|r
  · exact z.extend (f z j a s o) subset_union_left
  exact z.extend (t z j a r) subset_union_right

end
end CoulombR12.MarkedCost
