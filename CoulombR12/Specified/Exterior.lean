import CoulombR12.Specified.Transfer
import CoulombR12.Specified.Slice

/-! Tree geometry and the free exterior product, allowing arbitrary marked edges inside. -/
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

include home tree held loc in
lemma closed (i : H.verts) (h : ¬outside J₄ i) :
    ∀ j ∈ (treePath B₁.G B₁.tree B₁.root i).support, ¬outside J₄ j := by
  suffices ∀ G : SimpleGraph H.verts, G = q₀.tree → ∀ t : G.IsTree,
      ∀ j ∈ (treePath G t root i).support, ¬outside J₄ j by
    rw [loc.start]; exact this B₁.G loc.graph B₁.tree
  intro G eq t
  subst G
  exact held.closed home i h

include home tree held loc edge₁ no off in
lemma usable :
    8 ≤ Integrals.count B₁ x y (outside J₄) ∨
    ∀ i, B₁.free s(x,y) i → outside J₄ i := by
  suffices ∀ G : SimpleGraph H.verts, G = q₀.tree → ∀ t : G.IsTree,
      8 ≤ (treePath G t x y).edges.countP (roughExteriorEdge (outside J₄)) ∨
        ∀ i, roughPathPin G t root s(x,y) i → outside J₄ i by
    rw [←loc.start] at this
    exact this B₁.G loc.graph B₁.tree
  intro G eq t
  subst G
  exact (held.usable_out home edge₁ no off).2.2

include home tree held loc edge₁ no off in
lemma short (lt : B₁.G.dist x y < 8) :
    ∀ i, B₁.free s(x,y) i → outside J₄ i := by
  refine (usable home tree held loc edge₁ no off).resolve_left ?_
  have b : Integrals.count B₁ x y (outside J₄) ≤ B₁.G.dist x y := by
    unfold Integrals.count
    exact List.countP_le_length.trans_eq (by
      rw [SimpleGraph.Walk.length_edges,treePath_length])
  exact (b.trans_lt lt).not_ge

include relax outside_free in
lemma exterior_fee (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    sectionCost (laws w cal₀ A v L U) D₀ E p z =
    sectionCost (ordinaryLaw w F.base A v q₀) D₀ E p z := by
  have eq : (fun j : ↥(D₀ᶜ) => laws w cal₀ A v L U j.val) =
      fun j => ordinaryLaw w F.base A v q₀ j.val := by
    funext j
    have h := Finset.mem_compl.mp j.property
    rw [Volume.price_eq w cal₀ A v L U j.val (relax j.val h),
      ite_eq_right (outside_free j.val h),one_smul]
  unfold sectionCost
  rw [eq]

end
end CoulombR12.Specified
