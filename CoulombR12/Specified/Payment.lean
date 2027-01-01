import CoulombR12.Specified.Fixed
import CoulombR12.Specified.Select

/-! The projected conditional payment when an exterior chord is present and all marks are internal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Specified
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

open Coordinates.Range (LocalLock)
open Specification (Lengths TimeLocal same_anchor)
open TreeVolume (incoming Held outside internal_iff)
open Successive (normalized orderly)
variable {J₄ : H.coe.Subgraph} {ξ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))}
    (lk : LocalLock q₀.order J₄)
    (gen : Ordering.Generated w B A k i hn hc q)
    (res : Ordering.Result w B A k i hn hc (.specified J₄ ξ cut) q₀)
    (home : root ∈ J₄.verts) (local₁ : ∀ x ∈ J₄.verts, TimeLocal J₄ u x)
    (tree : q₀.tree.IsTree) (held : Held tree J₄) (away : Away α root)

open Unmarked (back back_meas)
open Specification (Core inner freeIndex PinsOut)
open MixedPins (Placed array value clockAt atRoot)
open TreeVolume (assign receive receive_at freeEdge free_law)
open Restriction (sectionCost)
variable (loc : Placed B₁ q₀ root)
    (area : ∀ j : Ed q₀, j ∈ D₀ ↔ j.val ∈ J₄.edgeSet)
    (relax : ∀ j ∉ D₀, ¬paired q₀ j)
    (outside_free : ∀ j ∉ D₀, ¬tagged U q₀ j)

open TreeVolume (plant plant_at)
open Unmarked (Tests planted start_eq)
open Returns (Weights Threshold)
open Integrals (Sample Witnesses)
open ForceTree (Chord ShortPath)
open CoulombR12.Comparison (monitor)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ M₀ : ℕ} {Q₀ Q₁ : Finset (Sym2 H.verts)}
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o (u (times g₁)) U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
    (fix : StaysFixed J₄ D₀ u U Y₀ i)
    (test : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ Q₁ Q₀ ask)
    (yes : ask P (times g₁))
    (external : ∀ x y, s(x,y) ∈ Q₀ → ∀ j, B₁.free s(x,y) j → outside J₄ j)

open Volume (ordinaryLaw constant extent ceiling)
open Restriction (measurable_support)

variable (large : extent w F.base ≤ ForceTree.window F C)
    (field : B₁.B = Window.canonical F.toDensity)
    (budget : Short.Estimates.{0} F S₀ cal₀ w A c₀ d₁ D₁ m₁ C (Primitive.cap F C)
      (ForceTree.window F C) (constant w F.base A) (ceiling w F.base A) 3
      (ForceTree.region F C) n)
    (kp : 1 ≤ B₁.G.edgeFinset.card)
    (one : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ {s(x,y)} Q₀ ask)
    (path : B₁.G.dist x y < 8 → s(x,y) ∈ Q₀)
    (edge₁ : H.coe.Adj x y) (no : ¬q₀.tree.Adj x y) (off : s(x,y) ∉ J₄.edgeSet)
    (stable : ∀ j, J₂.Adj root j → j ∈ J₄.verts)

open Restriction (factor localCost)

def quick (B₁ : CoulombR12.Route.Frame H.verts a σ) (x y : H.verts) :=
  if B₁.G.dist x y < 8 then ({s(x,y)} : Finset (Sym2 H.verts)) else ∅

def residue (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C L₀ : ℝ) (k b : ℕ) (cal₀ : Calibration F.base)
    (U : Set (Sym2 (Fin n))) (L : Volume.Shell q₀) (D₀ S : Finset (Ed q₀))
    (h : Config (Ed q₀) → ℝ≥0∞) :=
  factor F w A Z v k b q₀ * (localCost (laws w cal₀ A v L U) D₀ h *
    (Restriction.outside (laws w cal₀ A v L U) U D₀ S L₀ ^ (4/5:ℝ) *
      Integrals.price F C (ceiling w F.base A) n q₀.tree.edgeFinset.card 1 ^ (1/5:ℝ)))

include src prep plan major home tree held loc area relax outside_free fix large field budget
  kp edge₁ no off stable in
theorem payment (tested : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ {s(x,y)} (quick B₁ x y) ask)
    (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f) (mh : Measurable h) :
    Volume.payment F.base Ω R f ≤ residue F w A Z v C L₀ k b cal₀ U L D₀ S h := by
  obtain ⟨g,mg,e,b⟩ := src.upper prep plan mt mr mf
  refine b.trans (mul_le_mul_right (e.holder_bound prep plan major mg mh ?_) _)
  have path : B₁.G.dist x y < 8 → s(x,y) ∈ quick B₁ x y := fun l => by simp [quick,l]
  have out : ∀ i j, s(i,j) ∈ quick B₁ x y → ∀ l, B₁.free s(i,j) l → outside J₄ l := by
    intro i j z
    by_cases d : B₁.G.dist x y < 8
    · have eq : s(i,j) = s(x,y) := by simpa [quick,d] using z
      rw [eq]; exact short home tree held loc edge₁ no off d
    simp [quick,d] at z
  exact use_fixed e prep plan home tree held loc area relax outside_free fix out large
    field budget kp tested path edge₁ no off stable mg

end
end CoulombR12.Specified
