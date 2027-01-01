import CoulombR12.Seeds.Record

/-! A Borel internal bound uniform on all representatives, with no increase in local cost. -/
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

def recorded (D₂ : Finset (Ed q₀)) (s : ℝ) (h₀ h₁ : Config (Ed q₀) → ℝ≥0∞) :=
  (∀ p z, ∀ q, equal D₂ᶜ p q → h₁ (p,z) = h₁ (q,z)) ∧
  (∀ p q, code q₀ s p = code q₀ s q → h₁ p = h₁ q) ∧
  (∀ p t, (∀ q, code q₀ s q = code q₀ s p → t ≤ h₀ (extend D₂ (read D₂ q))) → t ≤ h₁ p)

theorem record (ν : Ed q₀ → Measure RoughPin) [∀ j, SigmaFinite (ν j)]
    (D₂ : Finset (Ed q₀)) (s : ℝ) (m : Measurable h₀) :
    ∃ h₁, Measurable h₁ ∧ recorded D₂ s h₀ h₁ ∧ localCost ν D₂ h₁ ≤ localCost ν D₂ h₀ := by
  let μ := (volume : Measure PhasePoint).prod (Measure.pi (fun j : D₂ => ν j))
  have : BorelSpace (D₂ → RoughPin) := inferInstance
  have : BorelSpace (Inner D₂) := Prod.borelSpace
  have : BorelSpace (Ed q₀ → PhasePoint) := inferInstance
  have : BorelSpace (Ed q₀ → Cell) := inferInstance
  have : BorelSpace ((Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) := Prod.borelSpace
  have : BorelSpace (Times q₀ × PhasePoint × (Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) :=
    Prod.borelSpace
  have v : Measurable (view D₂ s) := (code_meas ..).comp (extend_meas D₂)
  obtain ⟨G,mG,a,l⟩ := Specification.envelope μ v (m.comp (extend_meas D₂))
  let h₁ := G ∘ view D₂ s ∘ read D₂
  refine ⟨h₁,mG.comp (v.comp (read_meas _)),⟨?_,?_,?_⟩,?_⟩
  · intro p z q e
    exact congrArg (G ∘ view D₂ s) (read_eq e)
  · intro p q e
    exact congrArg G (coded e)
  · intro p t b
    refine l _ _ ?_
    intro x e
    obtain ⟨y,k,rfl⟩ := splice e
    exact b y k
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod a] with z e
  refine lintegral_mono_ae ?_
  filter_upwards [e] with y g
  change h₁ (extend D₂ (z,y)) ≤ h₀ (extend D₂ (z,y))
  simpa only [h₁,comp_apply,read_extend] using g

end
end CoulombR12.Seeds
