import CoulombR12.Seeds.Choice
import CoulombR3.Section3.SeedEnvelope

/-! Recording the internal pins only, keeping the cell rather than the representative on lost edges. -/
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

abbrev Inner (D₂ : Finset (Ed q₀)) := PhasePoint × (D₂ → RoughPin)

def extend (D₂ : Finset (Ed q₀)) (x : Inner D₂) : Config (Ed q₀) :=
  (updateFinset 0 D₂ x.2,x.1)

def read (D₂ : Finset (Ed q₀)) (x : Config (Ed q₀)) : Inner D₂ :=
  (x.2,fun j => x.1 j.val)

lemma extend_meas (D₂ : Finset (Ed q₀)) : Measurable (extend D₂) :=
  (measurable_updateFinset.comp measurable_snd).prodMk measurable_fst

lemma read_meas (D₂ : Finset (Ed q₀)) : Measurable (read D₂) :=
  measurable_snd.prodMk (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp measurable_fst)

lemma read_extend (x : Inner D₂) : read D₂ (extend D₂ x) = x := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp [read,extend,updateFinset]

lemma read_eq (h : equal D₂ᶜ p₀ p₁) :
    read D₂ (p₀,z) = read D₂ (p₁,z) :=
  Prod.ext rfl (funext fun j => (h j.val (Finset.notMem_compl.mpr j.2)).symm)

def view (D₂ : Finset (Ed q₀)) (s : ℝ) := FirstEquality.code q₀ s ∘ extend D₂

lemma coded (h : FirstEquality.code q₀ s X₁ = FirstEquality.code q₀ s X₂) :
    view D₂ s (read D₂ X₁) = view D₂ s (read D₂ X₂) := by
  simp only [FirstEquality.code,Prod.mk.injEq] at h
  simp only [view,Function.comp_apply,FirstEquality.code,Prod.mk.injEq]
  refine ⟨funext fun j => ?_,h.2.1,funext fun j => ?_,funext fun j => ?_⟩
  · by_cases u : j ∈ D₂
    · simpa [read,extend,observedTimes,updateFinset,u] using congrFun h.1 j
    simp [extend,observedTimes,updateFinset,u]
  · by_cases u : j ∈ D₂
    · simpa [read,extend,updateFinset,u] using congrFun h.2.2.1 j
    simp [extend,updateFinset,u]
  by_cases u : j ∈ D₂
  · simpa [read,extend,updateFinset,u] using congrFun h.2.2.2 j
  simp [extend,updateFinset,u]

lemma splice {x : Inner D₂} (e : view D₂ s x = view D₂ s (read D₂ X₁)) :
    ∃ y, FirstEquality.code q₀ s y = FirstEquality.code q₀ s X₁ ∧ read D₂ y = x := by
  refine ⟨(updateFinset X₁.1 D₂ x.2,x.1),?_,?_⟩
  · simp only [view,comp_apply,FirstEquality.code,Prod.mk.injEq] at e
    simp only [FirstEquality.code,Prod.mk.injEq]
    refine ⟨funext fun j => ?_,e.2.1,funext fun j => ?_,funext fun j => ?_⟩
    · by_cases u : j ∈ D₂
      · simpa [read,extend,observedTimes,updateFinset,u] using congrFun e.1 j
      simp [observedTimes,updateFinset,u]
    · by_cases u : j ∈ D₂
      · simpa [read,extend,updateFinset,u] using congrFun e.2.2.1 j
      simp [updateFinset,u]
    by_cases u : j ∈ D₂
    · simpa [read,extend,updateFinset,u] using congrFun e.2.2.2 j
    simp [updateFinset,u]
  refine Prod.ext rfl (funext fun j => ?_)
  simp [read,updateFinset]

end
end CoulombR12.Seeds
