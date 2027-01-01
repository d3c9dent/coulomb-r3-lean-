import CoulombR12.Seeds.Test

/-! The original-time estimate retains omitted probabilities until after exact internal cancellation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
variable {u : Test a₀} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}
    {x₂' : State n} {μ₁ : Sym2 (Fin n) → Measure ℝ}

lemma drop_omitted (sch : Dates.Schedule cal A w.p d M P) :
    omittedIntegral a₀.q (clocks w B A M a₀ hn hc) T₀ t₁ ≤ 1 := by
  let μ := clocks w B A M a₀ hn hc
  let ν (j : FirstEquality.Rest (label a₀.q)) := Pins.along H μ j.val
  have f : ∀ j, IsFiniteMeasure (μ j) := Chords.clock_finite sch.setup B A w a₀.i M _
  have p (j : FirstEquality.Rest (label a₀.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa only [ν,Pins.along,z,↓reduceIte,μ] using clocks_pos (hn:=hn) (hc:=hc) sch a₀ j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (Specification.probability (ν j)) :=
    fun j => Specification.normalized (p j)
  have f₃ : IsProbabilityMeasure (probabilities a₀.q μ) := by
    change IsProbabilityMeasure (Measure.pi (fun j => Specification.probability (ν j)))
    infer_instance
  exact prob_le_one (μ:=probabilities a₀.q μ)

lemma unchanged (incl : ∀ t ∈ T₀, (x₂',t) ∈ u.event)
    (bound : ∀ t ∈ T₀, u.Controls B A v hn hc (project a₀.q t)
      (raw w B A M a₀ hn hc T₀ B₀ (project a₀.q t))) :
    u.Transfer B A M v hn hc x₂' T₀ B₀ := by
  refine ⟨_,le_rfl,fun t h => ?_⟩
  have p := right_ne_zero_of_mul h
  refine ⟨(pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr p).trans_le (measure_mono (fun j m => incl _ m)))),?_⟩
  obtain ⟨r,a⟩ := nonempty_of_measure_ne_zero p
  simpa only [Specification.project_stitch] using bound (stitch a₀.q (t,r)) a

/-- Covering a representative after exact cancellation suffices at every original time. -/
lemma ordinary (sch : Dates.Schedule cal₀ A w.p d M P)
    (incl : ∀ t ∈ T₀, (x₂',t) ∈ u.event)
    (real : ∀ t ∈ T₀, Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode u.side
      (project a₀.q t) (u.seat.u (project a₀.q t)) a₀.F a₀.S P)
    (bound : ∀ t ∈ T₀, ∀ L : Volume.Shell a₀.q, Volume.OnShell L a₀.F hn hc →
      ∀ z, reads u.seat P (project a₀.q t) (boxScaleP0 n v) z →
        Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc * B₀ ≤
          u.upper L (extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) z)))) :
    u.Transfer F.base A M v hn hc x₂' T₀ B₀ := by
  apply unchanged incl
  intro t m L s z h
  rw [raw,invFactor,internal,←mul_assoc,←mul_assoc,Restriction.cancel (real _ m)]
  exact (mul_le_of_le_one_right' (drop_omitted (B:=F.base) (a₀:=a₀) (hn:=hn) (hc:=hc) (T₀:=T₀) (t₁:=project a₀.q t) sch)).trans
    ((mul_le_mul_right (min_le_left ..) _).trans (bound t m L s z h))

end
end CoulombR12.Seeds
