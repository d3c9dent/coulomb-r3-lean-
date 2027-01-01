import CoulombR12.Stamped.Boxes
import CoulombR12.Unmarked.Reference
import CoulombR3.Section3.PlainTags

/-! Tree stamp feasibility from the retained dates and projection of feasible full stamps. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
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

open TreeVolume (stamp bridges)
open Restriction (localCost margin)
open Volume (ordinaryLaw ceiling)
open Counting (feasible prob Tags)
variable {P₁ : ℝ} {n₃ : 3 ≤ (n:ℝ)}

open TreeVolume (project)
def bins (T : ℝ) (p : 3 ≤ (n:ℝ)) (q : Branch H) (t : Times q) :
    Tags q.tree (blockCount n) := fun e => wordBin T p (t e)

def boxes (T : ℝ) (p : 3 ≤ (n:ℝ)) (q : Branch H) (a : Tags q.tree (blockCount n))
    (j : Ed q) := stamp T p (a j)

def Within (T R : ℝ) (q : Branch H) (ask : GroupSystem n → Times q → Prop) :=
  ∀ (P : GroupSystem n) (t : Times q), ask P t → ∀ p : 3 ≤ (n:ℝ),
    bins T p q t ∈ feasible q.tree (blockCount n) R

lemma in_bins (s : q₀.tree ≤ H.coe) (p : 3 ≤ (n:ℝ)) (t : Pins.Times n)
    (m : stampVariation (Pins.restamp H (Pins.bins _ σ p) t) ≤ P₁) :
    bins σ p q₀ (project q₀ t) ∈ feasible q₀.tree (blockCount n) P₁ := by
  refine FirstEquality.mem_feasible _ _ _ (le_trans ?_ m)
  refine FirstEquality.stamp_inclusion (f:=Subtype.val) Subtype.val_injective
    (fun _ _ a => s a) ?_
  intro x y a
  have l : s(x,y) ∈ q₀.tree.edgeSet := a
  have g : s(x.val,y.val) ∈ H.edgeSet := s a
  simp only [Counting.tagged,l,↓reduceDIte,Pins.restamp,g,↓reduceIte]
  rfl

lemma exact_time (s : q₀.tree ≤ H.coe) (p : 3 ≤ (n:ℝ)) (t : Pins.Times n)
    (m : t ∈ Dates.admitted B A w (labels hn hc) H k b d M Z J hn) :
    bins B.T p q₀ (project q₀ t) ∈ feasible q₀.tree (blockCount n) (Pins.variationCap Z (Pins.shifts w.g k b)) :=
  in_bins s p t m.2.1

variable (within₀ : Within σ P₁ q₀ ask)
include env within₀ in
lemma envelope (n₃ : 3 ≤ (n:ℝ)) (D : Finset (Ed q₀)) (p : Ed q₀ → RoughPin) (z : PhasePoint)
    (e : g (p,z) ≠ 0) :
    p ∈ region (feasible q₀.tree (blockCount n) P₁) (boxes σ n₃ q₀) D := by
  obtain ⟨P,_,_,_,ok,_⟩ := env.witness (p:=p) (z:=z) (pos_iff_ne_zero.mpr e)
  exact mem_iUnion₂.mpr ⟨_,within₀ P _ ok n₃,fun _ _ => rfl⟩

end
end CoulombR12.Stamped
