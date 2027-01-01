import CoulombR12.Anchors.Actual
import CoulombR12.Anchors.Sigma

/-! Pass from raw block translations on edges to independent rows at non-root vertices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Anchors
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}


open FirstEquality (picture snap watch code picture_meas code_meas)
open TreeVolume (Config pack Cell)
open Volume (payment Admitted weak weakFactor)
variable {u : Times q₀ → H.verts → ℝ} {R R' : Set (State n × Times q₀)}
    {f : State n × Times q₀ → ℝ≥0∞} {g : Config (Ed q₀) → ℝ≥0∞}
    {τ : State n → ℝ} {Ω : State n → Ed q₀ → Measure ℝ} {y₀ : State n}
    {S : Finset (Ed q₀)} {J₂ : SimpleGraph H.verts}

open Restriction (Source Envelope Prepared Plan Majorant)
open Measured (Data times points Band)
open scoped CoulombR12.Volume
open Volume (iid total clock)
variable {ask : GroupSystem n → Times q₀ → Prop} {c₁ : State n → ℝ≥0∞}
variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
    (env : Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g)
open MixedPins (weakPrice totalPrice equal extCost graph paid room pathTime)
variable {D₀ : Finset (Ed q₀)} {L₀ ρ₁ : ℝ} {c₂ : ℝ≥0∞}
    {p₀ : Ed q₀ → RoughPin}
    {ν : Ed q₀ → Measure RoughPin} {h : Config (Ed q₀) → ℝ≥0∞} {B₂ : ℝ≥0∞}
open Volume (laws)
open TreeVolume (integrate)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)
open TreeVolume (assign plant plant_at plant_zero plant_mp incoming)
open Restriction (support)
open MixedPins (Placed array value)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))} {K₀ K₁ : ℝ}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (noblock : ∀ j, ¬paired q₀ j)
    (clear : ∀ j, ¬tagged U q₀ j)
open Unmarked (back start event)
open Volume (ordinaryLaw constant extent ceiling)
open Retiming (Schedule)

open Retiming (gross)
include tree away in
lemma assign_eq (ν : Ed q₀ → Measure RoughPin) :
    assign tree root (gross ν (blocks q₀) a σ) =
    gross (assign tree root ν) (children α) a σ := by
  funext x
  by_cases h : x = root
  · subst x
    simp [assign,gross,start_free away]
  have k : x ∈ children α ↔ incoming tree root ⟨x,h⟩ ∈ blocks q₀ := by
    rw [block,←child tree away,(away.endpoints tree ⟨x,h⟩).1]
  simp only [gross,assign,dite_eq_left h,k]

include tree away in
theorem reindex (ν : Ed q₀ → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (me : MeasurableSet E) :
    ((Measure.pi (gross ν (blocks q₀) a σ)).prod volume) E =
      ((Measure.pi (gross (assign tree root ν) (children α) a σ)).prod volume) (event α root E) := by
  rw [←assign_eq tree away]
  let ρ := gross ν (blocks q₀) a σ
  have sig : ∀ j, SigmaFinite (ρ j) := Retiming.sigma (blocks q₀) a σ
  have fin : ∀ j, SigmaFinite (assign tree root ρ j) := by
    intro j; unfold assign; split <;> infer_instance
  have h := (plant_sigma tree away ρ).prod (MeasurePreserving.id (volume : Measure PhasePoint))
  have e : (Prod.map (plant tree away) id) ⁻¹' (event α root E) = E := by
    ext z
    simp [Unmarked.event,plant_zero,Unmarked.planted]
  have v := h.measure_preimage (Unmarked.event_meas α root me).nullMeasurableSet
  rwa [e] at v

lemma active [∀ j, IsFiniteMeasure (ν j)] :
    ∀ᵐ z : Config (Ed q₀) ∂(Measure.pi (gross ν (blocks q₀) a σ)).prod volume,
      ∀ j ∈ blocks q₀, (z.1 j).1 ∈ Icc (-a) σ := by
  have sig := Retiming.sigma (ν:=ν) (blocks q₀) a σ
  let μ := gross ν (blocks q₀) a σ
  have ok (j : Ed q₀) (m : j ∈ blocks q₀) : ∀ᵐ x ∂μ j, x.1 ∈ Icc (-a) σ := by
    rw [show μ j = Retiming.flat a σ from ite_eq_left m]
    have t : ∀ᵐ x ∂Retiming.timeLaw a σ, x ∈ Icc (-a) σ := ae_restrict_mem measurableSet_Icc
    exact (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure PhasePoint))).ae t
  have g : ∀ᵐ p ∂Measure.pi μ, ∀ j ∈ blocks q₀, (p j).1 ∈ Icc (-a) σ :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun m =>
      (Measure.quasiMeasurePreserving_eval μ j).ae (ok j m)
  exact (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure PhasePoint))).ae g

end
end CoulombR12.Anchors
