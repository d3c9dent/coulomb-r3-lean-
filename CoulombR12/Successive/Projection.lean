import CoulombR12.Successive.Fixed

/-! Comparison of any two histories in a common projection of the measured tree. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t₀ U Y₀ Q)
variable (pr : Proper q₀.order)

variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t₀ U Y₀) (boxScaleP0 n v) Q y₂)
    (move : Moved q₀ U v₁ v₂)

def middleSafe (q : Branch H) (V : Set H.verts) :=
  ∀ x ∈ V, ∀ y, q.order.π.middle = some s(x,y) → y ∈ V

structure Projection (q : Branch H) (U : Set (Sym2 (Fin n))) (root parent child : H.verts)
    (tags weak : Set (Sym2 H.verts)) (v₁ v₂ : Times q)
    (y₁ y₂ : Phases (Ed q) × PhasePoint) (v C₀ : ℝ) : Prop where
  home : q.order.z root = root
  step : Down q.tree root parent child
  current : s(parent,child) ∈ tags
  marked : ∀ e ∈ tags, embedEdge H e ∈ U ∧ e ∈ q.tree.edgeSet
  rank : ∀ x y, Down q.tree root x y → s(x,y) ∈ tags ∪ weak →
    q.tree.dist root parent ≤ q.tree.dist root x
  times : ∀ j, v₁ j ≠ v₂ j → j.val ∈ tags
  root_close : ‖y₁.2-y₂.2‖ ≤ C₀ * boxScaleP0 n v
  pins : ∀ j, j.val ∉ tags ∪ weak → y₁.1 j = y₂.1 j
  middle : parent ≠ root → middleSafe q (left q.tree root tags weak)

variable (sec : Projection q₀ U root parent child tags weak v₁ v₂ y₁ y₂ v C₀)

include sec in
lemma clocks : Moved q₀ U v₁ v₂ :=
  fun j h => (sec.marked _ (sec.times j h)).1

include sec in
lemma moved_labels (e : Sym2 (Fin n)) (h : putTimes q₀ v₁ e ≠ putTimes q₀ v₂ e) :
    ∃ j ∈ tags, embedEdge H j = e := by
  by_cases f : e ∈ Set.range (label q₀)
  · obtain ⟨j,rfl⟩ := f
    rw [put_eq,put_eq] at h
    exact ⟨j.val,sec.times j h,rfl⟩
  exact (h ((put_out v₁ _ f).trans (put_out v₂ _ f).symm)).elim

include r₁ r₂ pr a₁ a₂ sec in
theorem project (bar : A.Tbar ≤ 1) (fit : Fits α use v₁ (scene q₀ i v₁ t₀ U Y₀))
    (T : Twin P Q) (ch : Changed F.base A H T.size T.l.one weak)
    (ch' : Changed F.base A H T.size T.r.one weak) :
    Cut T F.base A q₀.tree (scene q₀ i v₁ t₀ U Y₀) (scene q₀ i v₂ t₀ U Y₀)
      tags weak root parent child v 8 (2*C₀) := by
  have z := clocks sec
  refine ⟨sec.step,root_start r₁ r₂ pr a₁ a₂ z sec.home sec.root_close,fun e =>
    ⟨⟨r₁.span.2.2,r₁.span.2.1,sec.step,e,sec.current,sec.rank⟩,r₁.span.1,sec.marked,ch,ch',
    fun j _ => moved_labels sec j,fun x _ y _ => (stable_anchors r₁ r₂ pr z).2 x y,?_,?_⟩⟩
  · intro x y m h
    let j : Ed q₀ := ⟨s(x,y),m⟩
    have eq : v₁ j = v₂ j := by_contra fun a => h (.inl (sec.times _ a))
    exact fixed r₁ r₂ pr a₁ a₂ z bar fit j rfl eq (sec.pins j h)
  exact fun x i y j m => (j (sec.middle e x i y m)).elim

end
end CoulombR12.Successive
