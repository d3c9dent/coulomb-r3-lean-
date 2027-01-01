import CoulombR12.CycleChance.Fibre

/-! Evaluation on one omitted edge, allowing nonmeasurable choices within the fixed tree fibre. -/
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

include pay in
lemma marginal (x : Point obs cal d M ε v η k b a₀) (j : Sym2 (Fin n))
    (m : j ∈ H.edgeSet) (a : j ∉ Set.range (label a₀.q)) :
    (probabilities a₀.q (clock x)).map (fun r => stitch a₀.q (project a₀.q x.p,r) j) =
      Specification.probability (clock x j) := by
  let μ := clock x
  let ν (j : Rest (label a₀.q)) := Pins.along H μ j.val
  have sch := (pay.survey.post x.z.x).1.toSchedule
  have f : ∀ j, IsFiniteMeasure (μ j) := Chords.clock_finite sch.setup F.base A w a₀.i M _
  have p (j : Rest (label a₀.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa only [ν,Pins.along,z,↓reduceIte,μ,clock] using
        Seeds.clocks_pos (hn:=obs.hn) (hc:=obs.hc x.z.x) sch a₀ j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (Specification.probability (ν j)) :=
    fun j => Specification.normalized (p j)
  let i : Rest (label a₀.q) := ⟨j,a⟩
  have e : (fun r => stitch a₀.q (project a₀.q x.p,r) j) = Function.eval i := by
    funext r
    rw [stitch,dite_eq_right a]
  rw [e]
  refine (measurePreserving_eval (fun j => Specification.probability (ν j)) i).map_eq.trans ?_
  simp [ν,i,Pins.along,m,μ]

lemma slice {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {E : Set Y}
    {t : Y → ℝ} {ρ g : ℝ → ℝ≥0∞} (md : Measurable ρ) (mg : Measurable g)
    (mt : Measurable t) (law : μ.map t ≤ volume.withDensity ρ)
    (h : ∀ y ∈ E, K * ρ (t y) ≤ g (t y)) :
    K * μ E ≤ ∫⁻ s, g s := by
  let D := {s | K * ρ s ≤ g s}
  have m : MeasurableSet D := measurableSet_le (measurable_const.mul md) mg
  have a : E ⊆ t ⁻¹' D := h
  refine (mul_le_mul' le_rfl (measure_mono a)).trans ?_
  rw [← Measure.map_apply mt m]
  refine (mul_le_mul' le_rfl (law D)).trans ?_
  rw [withDensity_apply _ m,← lintegral_const_mul _ md,← lintegral_indicator m]
  apply lintegral_mono
  intro s
  by_cases b : s ∈ D
  · rw [indicator_of_mem b]
    exact b
  rw [indicator_of_notMem b];exact bot_le

end
end CoulombR12.CycleChance
