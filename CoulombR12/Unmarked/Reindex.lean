import CoulombR12.Restriction.Whole
import CoulombR12.Restriction.Prepared
import CoulombR12.Integrals.UseCoarse
import CoulombR3.Section3.CoarseReindex

/-! Index ordinary relative pins by their children, adjoining a deterministic dummy at the root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unmarked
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

def back (α : Orientation q₀) (p : H.verts → RoughPin) : Ed q₀ → RoughPin :=
  p ∘ α.child

def event (α : Orientation q₀) (root : H.verts) (E : Set (Config (Ed q₀))) :=
  {a : Config H.verts | a.1 root = 0 ∧ (back α a.1,a.2) ∈ E}

lemma back_meas (α : Orientation q₀) : Measurable (back α) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (α.child j)

lemma event_meas (α : Orientation q₀) (root : H.verts) (m : MeasurableSet E) :
    MeasurableSet (event α root E) :=
  (measurableSet_eq_fun ((measurable_pi_apply root).comp measurable_fst) measurable_const).inter
    (m.preimage (((back_meas α).comp measurable_fst).prodMk measurable_snd))

include tree away in
lemma planted (p : Ed q₀ → RoughPin) : back α (plant tree away p) = p :=
  funext (plant_at tree away p)

include tree away in
lemma event_volume (ν : Ed q₀ → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (m : MeasurableSet E) :
    ((Measure.pi ν).prod volume) E =
      ((Measure.pi (assign tree root ν)).prod volume) (event α root E) := by
  have fin : ∀ j, IsFiniteMeasure (assign tree root ν j) := by
    intro j; unfold assign; split <;> infer_instance
  have h := (plant_mp tree away ν).prod (MeasurePreserving.id (volume : Measure PhasePoint))
  have e : (Prod.map (plant tree away) id) ⁻¹' (event α root E) = E := by
    ext z
    simp [event,plant_zero,planted]
  have v := h.measure_preimage (event_meas α root m).nullMeasurableSet
  rwa [e] at v

include tree away noblock in
lemma array_back (eq : p₁ root = 0) :
    array α i t₀ U Y₀ (back α p₁) = p₁ := by
  funext y
  by_cases h : y = root
  · subst y
    have t : ¬∃ j, α.child j = root := fun ⟨j,v⟩ => away.ne j v
    simp [array,t,eq]
  let j := incoming tree root ⟨y,h⟩
  have e : α.child j = y := (away.endpoints tree ⟨y,h⟩).1
  have inj : Injective α.child := fun a b d => (TreeVolume.index tree away).injective
    (Subtype.ext d)
  rw [←e,MixedPins.entry inj,value,ite_eq_right (noblock j)]
  rfl

end
end CoulombR12.Unmarked
