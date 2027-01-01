import CoulombR12.Seeds.Scaled
import CoulombR3.Section3.SeedTransport

/-! The Borel projection covers every tree fibre of positive omitted probability almost surely. -/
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

open Passages.Graph (sums)
open Chords (clock headCost loss)
open FirstEquality (power power_plus power_le power_zero power_one power_times)
open Specification (omittedIntegral probabilities stitch)
variable {u : ℝ} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {J₀ : H.coe.Subgraph} {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {U₀ : Set (Times a₀.q)} {e₁ : Sym2 (Fin n)}
    (sch : Dates.Schedule cal A w.p d M P)
    (c : Compatible w B A β k hn hc a₀)
    (zeta : A.ζ = w.ζ)

open FirstEquality (Rest split_law Known)
open TreeVolume (label_injective)
open Specification (probability normalized stitch_meas product_prob normalize_ae stitch_split)
variable {μ : Sym2 (Fin n) → Measure ℝ} [∀ j, IsFiniteMeasure (μ j)]
    {R₁ : Set (State n × Times q₀)} {y₁ : State n}

lemma coverage (span : q₀.tree ≤ H.coe) (pos : ∀ j, μ j univ ≠ 0)
    (dom : Pins.timeProduct μ H ≪ Draws.reference n)
    (h : Draws.covers q₀ E R₁ y₁) (me : MeasurableSet E) (mr : MeasurableSet R₁) :
    ∀ᵐ v ∂Measure.pi (μ ∘ label q₀),
      omittedIntegral q₀ μ (Prod.mk y₁ ⁻¹' E) v ≠ 0 → (y₁,v) ∈ R₁ := by
  let ν (j : Rest (label q₀)) := Pins.along H μ j.val
  have pn (j : Rest (label q₀)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,Pins.along,z] using pos j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities q₀ μ) := by
    change IsProbabilityMeasure (Measure.pi (fun j => probability (ν j))); infer_instance
  let π := Measure.pi (μ ∘ label q₀)
  let test (z : Times q₀ × (Rest (label q₀) → ℝ)) :=
    (y₁,stitch q₀ z) ∈ E → (y₁,z.1) ∈ R₁
  have b : MeasurableSet {z | test z} :=
    ((show Known fun z => (y₁,stitch q₀ z) ∈ E from
      me.preimage (measurable_const.prodMk (stitch_meas q₀))).imp
        (mr.preimage (measurable_const.prodMk measurable_fst)))
  have a : Pins.along H μ ∘ label q₀ = μ ∘ label q₀ :=
    funext fun e => by simp [Pins.along,mem_label span e]
  have t := split_law (label_injective q₀) (Pins.along H μ)
  have l : ∀ᵐ z ∂(Measure.pi (Pins.along H μ)).map (FirstEquality.split (label q₀)), test z := by
    rw [ae_map_iff t.measurable.aemeasurable b]
    filter_upwards [dom.ae_le h] with z v
    unfold test
    rw [stitch_split]; exact v
  rw [t.map_eq,a] at l
  change ∀ᵐ z ∂π.prod (Measure.pi ν), test z at l
  rw [product_prob _ pn,Measure.prod_smul_right] at l
  have f := Measure.ae_ae_of_ae_prod (l.filter_mono (normalize_ae (π.prod (probabilities q₀ μ))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pn i))).ae_le)
  filter_upwards [f] with v hv
  intro hh
  by_contra neg
  apply hh
  apply measure_mono_null _ (ae_iff.mp hv)
  exact fun j a => fun u => neg (u a)

omit [∀ j, IsFiniteMeasure (μ j)] in
lemma complete (p : omittedIntegral q₀ μ (Prod.mk y₁ ⁻¹' E) t₁ ≠ 0) :
    ∃ t, (y₁,t) ∈ E ∧ project q₀ t = t₁ := by
  obtain ⟨r,h⟩ := nonempty_of_measure_ne_zero p
  exact ⟨_,h,Specification.project_stitch q₀ _ _⟩

end
end CoulombR12.Seeds
