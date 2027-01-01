import CoulombR12.Unmarked.Time
import CoulombR12.Retiming.Many

/-! Auxiliary times on paired rows and restoration of the actual dependent anchors. -/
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

def blocks (q : Branch H) := Finset.univ.filter (paired q)
def marks (q : Branch H) (U : Set (Sym2 (Fin n))) := Finset.univ.filter (tagged U q)
def children (α : Orientation q₀) := (blocks q₀).image α.child
def marked (α : Orientation q₀) (U : Set (Sym2 (Fin n))) := (marks q₀ U).image α.child

lemma block (j : Ed q₀) : j ∈ blocks q₀ ↔ paired q₀ j := by simp [blocks]
lemma mark (j : Ed q₀) : j ∈ marks q₀ U ↔ tagged U q₀ j := by simp [marks]

include tree away in
lemma inject : Injective α.child := fun _ _ e => (TreeVolume.index tree away).injective
    (Subtype.ext e)

include tree away in
lemma child (j : Ed q₀) : α.child j ∈ children α ↔ paired q₀ j := by
  rw [children,Finset.mem_image]
  exact ⟨fun ⟨k,m,e⟩ => inject tree away e ▸ (block k).mp m,fun h => ⟨j,(block j).mpr h,rfl⟩⟩

include away in
lemma start_free : root ∉ children α := by
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  exact away.ne j e

def reset (q : Branch H) (j : Ed q) (p : RoughPin) : RoughPin :=
  if paired q j then (0,p.2) else p

def erase (q : Branch H) (p : Ed q → RoughPin) := fun j => reset q j (p j)

lemma erase_meas (q : Branch H) : Measurable (erase q) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : paired q j
  · simp only [erase,reset,h,↓reduceIte]
    exact measurable_const.prodMk (measurable_pi_apply j).snd
  simp only [erase,reset,h,↓reduceIte]
  exact measurable_pi_apply j

def read (α : Orientation q₀) (p : H.verts → RoughPin) := erase q₀ (back α p)

def schedule (α : Orientation q₀) (i : ℕ) (mu : Measurable u) (U : Set (Sym2 (Fin n)))
    (Y₀ : Set (Sym2 H.verts)) : Schedule (children α) where
  time p x := if x ∈ children α then
      (scene q₀ i (times (read α p)) (u (times (read α p))) U Y₀).L.anchor x else (p x).1
  borel := by
    apply measurable_pi_iff.mpr
    intro x
    have tm : Measurable (fun p => times (read α p)) := measurable_pi_iff.mpr fun j =>
      ((measurable_pi_apply j).comp ((erase_meas q₀).comp (Unmarked.back_meas α))).fst
    by_cases h : x ∈ children α
    · simp only [h,↓reduceIte]
      exact (FirstEquality.anchor_meas mu x).comp tm
    simp only [h,↓reduceIte]
    exact (measurable_pi_apply x).fst
  respect := by
    intro p q r
    have g : times (read α p) = times (read α q) := by
      funext j
      by_cases t : paired q₀ j
      · simp [times,read,erase,reset,t]
      simpa [times,read,erase,reset,t,Unmarked.back] using r (α.child j)
    funext x
    rw [g,r x]
  leave := fun _ _ h => ite_eq_right h

variable (mu : Measurable u)

include tree away in
lemma unchanged (p : H.verts → RoughPin) :
    read α ((schedule α i mu U Y₀).pins p) = read α p := by
  funext j
  by_cases t : paired q₀ j
  · simp [read,erase,reset,t,Unmarked.back,Retiming.Schedule.pins]
  have j₀ := (child tree away j).not.mpr t
  exact congrArg (reset q₀ j) ((schedule α i mu U Y₀).fixed p j₀)


end
end CoulombR12.Anchors
