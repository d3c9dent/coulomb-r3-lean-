import CoulombR12.CycleChance.Billed
import CoulombR12.CycleRate.Tree
import CoulombR3.Section3.SpreadReal

/-! Identify the actual root and internal coordinates with the product in the integrated tree test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSeat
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
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)

abbrev View (a₀ : Specification.Route w H) := Config (Core a₀.q a₀.J)

def equiv (a₀ : Specification.Route w H) : ↥(internal a₀) ≃ Core a₀.q a₀.J :=
  Equiv.subtypeEquivRight fun j => Chords.inside_mem j

def view (a₀ : Specification.Route w H) (y : Space a₀) : View a₀ :=
  (fun i => y.2 ((equiv a₀).symm i),y.1)

lemma view_m (a₀ : Specification.Route w H) : Measurable (view a₀) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk measurable_fst

lemma view_at (a₀ : Specification.Route w H) (t : Times a₀.q)
    (y : Phases (Ed a₀.q) × PhasePoint) :
    view a₀ (recorded a₀ t y) = record a₀ t y := rfl

lemma preserves (a₀ : Specification.Route w H) (ν : Ed a₀.q → Measure RoughPin)
    [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (view a₀) (innerLaw ν (internal a₀))
      ((Measure.pi (fun i : Core a₀.q a₀.J => ν i.val)).prod volume) := by
  let e := equiv a₀
  let f := MeasurableEquiv.piCongrLeft (fun _ => RoughPin) e
  have a := measurePreserving_piCongrLeft (fun j : Core a₀.q a₀.J => ν j.val) e
  have eq : view a₀ = Prod.map f id ∘ Prod.swap := by
    funext y
    refine Prod.ext (funext fun i => ?_) rfl
    obtain ⟨j,rfl⟩ := e.surjective i
    change y.2 (e.symm (e j)) = f y.2 (e j)
    rw [Equiv.symm_apply_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => RoughPin) e y.2 j).symm
  rw [eq]
  exact (a.prod (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap

def bill (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (v : ℝ) {H : Full n} (a₀ : Specification.Route w H) (L : Volume.Shell a₀.q)
    (i : Core a₀.q a₀.J) := Volume.tariff w cal A v L a₀.F i.val

include z in
lemma law (f : View a₀ → ℝ≥0∞) (m : Measurable f) :
    (∫⁻ y, f (view a₀ y) ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) =
      integrate (pinLaw (bill w cal A v a₀ L)) f := by
  refine ((preserves a₀ (laws w cal A v L a₀.F)).lintegral_comp m).trans ?_
  have p : (fun i : Core a₀.q a₀.J => laws w cal A v L a₀.F i.val) =
      pinLaw (bill w cal A v a₀ L) := by
    funext i
    have h := (IntervalPermit.unmarked z.co z.plain i.val ((Chords.inside_mem _).mpr i.property)).2
    simp only [laws,Volume.law,Volume.clock,ite_eq_right h,pinLaw,bill,Measure.volume_eq_prod]
  rw [p]
  rfl

end
end CoulombR12.CycleSeat
