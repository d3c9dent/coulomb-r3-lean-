import CoulombR12.Seeds.Source

/-! Construct the joint exterior sector while keeping every internal clock fixed. -/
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
open FirstEquality (Known forget)
open MixedPins (graph)
open Selection (Subtree edges_inj levels count Scale get shell)
open Restriction (Prepared Plan Majorant)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (pay : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ G₀ m₁ M₀ J₁ obs)
    {acc : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁}
variable {v₁ : Times a₀.q}
    (hit : event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁ P v₁)
    (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (loc : Placed B₁ a₀.q a₀.origin)

lemma inside_mem (j : Ed a₀.q) : j ∈ internal a₀ ↔ j.val ∈ a₀.J.edgeSet :=
  Chords.inside_mem _

lemma Test.local_times (u : Test a₀) (x : H.verts) : Specification.TimeLocal a₀.J u.seat.u x :=
  fun _ _ e => congrFun (u.fixed _ _ fun j m => e j ((inside_mem j).mp m)) _

include hit in
lemma plan : Plan F A a₀.q a₀.mode u.seat.u a₀.F a₀.turn a₀.origin (internal a₀) S J₂
    (event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁) := by
  obtain ⟨x,_,a,eq,_⟩ := hit
  have outside (j) (m : j ∈ S) : j ∉ internal a₀ :=
    (mem_weak.mp (eq ▸ m)).1
  refine ⟨a.compat.proper,a₀.isRoot,a₀.away,?_,
    Finset.disjoint_left.mpr (fun _ m e => outside _ e m),?_,?_,u.seat.meas⟩
  · right
    rintro _ (⟨j,h,rfl,_⟩|⟨j,h,rfl,_⟩)
    · exact mt (inside_mem j).mpr (outside j h)
    exact mt (inside_mem j).mpr (outside j h)
  · intro p q eq
    apply u.fixed
    exact fun j m => congrArg Prod.fst (eq j (fun e => outside j e m))
  rintro P hn hc t ⟨x,rfl,h,r,s,_⟩
  refine ⟨?_,?_,h.low,s⟩
  · intro j m
    by_cases f : j ∈ internal a₀
    · exact Finset.mem_union_left _ f
    rw [r]
    exact Finset.mem_union_right _ (mem_weak.mpr ⟨f,.inr m⟩)
  intro j m no
  rw [r] at m
  exact (mem_weak.mp m).2.resolve_left no

include hit in
lemma covers : Stamped.Covers a₀.q a₀.F (internal a₀) S := by
  obtain ⟨x,_,_,rfl,_⟩ := hit
  intro j m
  by_cases f : j ∈ internal a₀
  · exact Finset.mem_union_left _ f
  exact Finset.mem_union_right _ (mem_weak.mpr ⟨f,.inl m⟩)

lemma bins : Stamped.Within F.base.T (Pins.variationCap Z (Pins.shifts w.g k b)) a₀.q
    (event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁) := by
  rintro _ _ ⟨_,_,a,_⟩; exact a.bins

lemma major (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂) :
    Majorant F w cal₀ A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode u.side
      u.seat.u a₀.F a₀.S a₀.turn a₀.origin u.seat.use L₁ (event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁)
      (testValue obs u.seat h₂) (internal a₀) h₂ :=
  majorant rec₁ (by rintro _ _ ⟨x,p,_⟩;exact ⟨x,p⟩)

end
end CoulombR12.Seeds
