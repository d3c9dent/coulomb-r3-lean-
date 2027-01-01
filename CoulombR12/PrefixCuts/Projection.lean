import CoulombR12.PrefixCuts.Local
import CoulombR12.PrefixCuts.Section

/-! A separated mark cannot cut a paired block. Obtain all required comparisons without fixing anchors on deleted branches. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ t'₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t'₀ U Y₀ Q)


variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂)

/-- Equality only for the root and the paired anchors actually retained
by the cut. All other components can have independent anchor lists. -/
structure Anchored (q : Branch H) (i : ℕ) (root parent : H.verts)
    (tags weak : Set (Sym2 H.verts)) (v₁ v₂ : Times q)
    (t₀ t'₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts)) : Prop where
  first : (scene q i v₁ t₀ U Y₀).L.anchor root = (scene q i v₂ t'₀ U Y₀).L.anchor root
  local_eq : parent ≠ root →
    ∀ x ∈ left q.tree root tags weak, ∀ y ∈ left q.tree root tags weak, q.order.R.Adj x y →
      (scene q i v₁ t₀ U Y₀).L.anchor x = (scene q i v₂ t'₀ U Y₀).L.anchor x

variable (sec : Projection q₀ U root parent child tags weak v₁ v₂ y₁ y₂ v C₀)

include r₁ sec in
lemma no_split (a : q₀.tree.Adj x parent) (h : s(x,parent) ∉ tags ∪ weak) :
    ¬q₀.order.R.Adj x parent := by
  intro e
  let j : Ed q₀ := ⟨s(x,parent),a⟩
  obtain ⟨_,hn,hc,b,g⟩ := r₁.pay
  have p := (r₁.tags hn hc j).mp (r₁.pair_tag j e)
  have z := (sec.marked _ sec.current).1
  have m : H.Adj x parent := r₁.span.2.1 a
  have l : H.Adj parent child := r₁.span.2.1 sec.step.1
  have t := (g.dist s(parent.val,child.val) l).mpr z
  apply b.single _ p (labels hn hc s(parent.val,child.val)) _ t
  apply shared hn hc m.ne l.ne
  intro d
  have eq := names (x:=parent) (y:=child) s(x,parent) d.symm
  apply h
  rw [eq]
  exact .inl sec.current

include r₁ r₂ a₁ a₂ sec in
theorem project (bar : A.Tbar ≤ 1) (fit : Fits α use v₁ (scene q₀ i v₁ t₀ U Y₀))
    (together : Anchored q₀ i root parent tags weak v₁ v₂ t₀ t'₀ U Y₀)
    (T : Twin P Q) (ch : Changed B A H T.size T.l.one weak)
    (ch' : Changed B A H T.size T.r.one weak) :
    Transition T B A q₀.tree (scene q₀ i v₁ t₀ U Y₀) (scene q₀ i v₂ t'₀ U Y₀)
      tags weak root parent child v 8 (2*C₀) := by
  refine ⟨sec.step,first_pin r₁ r₂ a₁ a₂ together.first sec.root_close,fun e =>
    ⟨⟨r₁.span.2.2,r₁.span.2.1,sec.step,e,sec.current,sec.rank⟩,r₁.span.1,sec.marked,ch,ch',
    fun j _ => moved_labels sec j,together.local_eq e,?_,?_⟩⟩
  · intro x hx y hy m h
    let j : Ed q₀ := ⟨s(x,y),m⟩
    have eq : v₁ j = v₂ j := by_contra fun a => h (.inl (sec.times _ a))
    apply fixed_here r₁ r₂ a₁ a₂ bar fit j rfl eq (sec.pins j h)
    rcases hy with hy|rfl
    · exact together.local_eq e x hx y hy
    intro k
    exact (no_split r₁ sec m h k).elim
  exact fun x i y j m => (j (sec.middle e x i y m)).elim

end
end CoulombR12.PrefixCuts
