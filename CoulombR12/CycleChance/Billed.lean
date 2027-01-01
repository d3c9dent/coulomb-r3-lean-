import CoulombR12.CycleChance.Marginal
import CoulombR12.CycleChance.Law
import CoulombR12.CycleChance.Issue

/-! Direct density or a persistent comparison hit, on exactly the same conditional sample. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleChance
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
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)

variable (ep : 0 < η) {pair : a₀.J.verts × a₀.J.verts}

include pay caps ep in
theorem billed (ch : Spread.loose a₀ pair)
    (m : Spread.side a₀ pair ∈ (graphOf a₀).edgeSet)
    (g : Space a₀ → ℝ → ℝ≥0∞) (mg : Measurable (uncurry g))
    (money : ∀ L : Volume.Shell a₀.q,
      (∫⁻ y, ∫⁻ t, g y t ∂volume ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) ≤
        K * Seeds.target θ v a₀)
    (pays : ∀ x, u x →
      x.cost * normal x.z (Spread.side a₀ pair) (x.p (Spread.side a₀ pair)) ≤
        g x.record (x.p (Spread.side a₀ pair)) ∨ x.cost ≤ ∫⁻ t, g x.record t) :
    Cover θ K u := by
  intro L
  refine ⟨fun y => ∫⁻ t, g y t,mg.lintegral_prod_right',money L,?_⟩
  intro x _
  by_cases f : x.cost ≤ ∫⁻ t, g x.record t
  · exact (mul_le_of_le_one_right' (chance_le pay x)).trans f
  let j := Spread.side a₀ pair
  let t := fun r => stitch a₀.q (project a₀.q x.p,r) j
  have mt : Measurable t := (measurable_pi_apply j).comp ((Specification.stitch_meas a₀.q).comp
    (measurable_const.prodMk measurable_id))
  have l := (marginal pay x j ch.mem ch.out).le.trans (clock_le pay caps ep x m)
  refine slice (normal_m x.z j) (mg.comp (measurable_const.prodMk measurable_id)) mt l ?_
  rintro r ⟨y,a,_,b,e,h⟩
  have p := pays y h
  rw [same a,a,b,e] at p
  exact p.resolve_right f

end
end CoulombR12.CycleChance
