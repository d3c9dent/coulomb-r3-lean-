import CoulombR12.Successive.Anchors
import CoulombR12.Successive.Compare
import CoulombR12.Volume.Supplement

/-! On actual histories only singleton times can vary in a marked projection. -/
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

variable {G : SimpleGraph H.verts} {root parent child a₁ a₂ : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (segment castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t₀ U Y₀ Q)
variable (pr : Proper q₀.order)

include r₁ in
lemma singleton_endpoint (e : q₀.tree.Adj x y) (tag : s(x.val,y.val) ∈ U)
    (sep : ¬q₀.order.R.Adj x y) (z : H.verts) : ¬q₀.order.R.Adj y z := by
  intro f
  obtain ⟨_,hn,hc,h,g⟩ := r₁.pay
  have l : H.Adj x y := r₁.span.2.1 e
  have v : H.Adj y z := r₁.span.2.1 (r₁.span.1 (r₁.sound.sub f))
  have p := (g.dist s(x.val,y.val) l).mpr tag
  let j : Ed q₀ := ⟨s(y,z),r₁.span.1 (r₁.sound.sub f)⟩
  have k := (r₁.tags hn hc j).mp (r₁.pair_tag j f)
  apply ExteriorBounds.single h _ p (labels hn hc s(y.val,z.val)) _ k
  apply shared hn hc l.ne v.ne
  intro a
  rcases Sym2.eq_iff.mp a with u|u
  · exact l.ne u.1.symm
  have t : z = x := Subtype.ext u.2
  exact sep (by rw [←t]; exact f.symm)

def Moved (q : Branch H) (U : Set (Sym2 (Fin n))) (v₁ v₂ : Times q) :=
  ∀ j, v₁ j ≠ v₂ j → tagged U q j

include r₁ r₂ in
lemma variation (move : Moved q₀ U v₁ v₂) :
    Varies q₀.order (putTimes q₀ v₁) (putTimes q₀ v₂) := by
  intro e a h
  induction e using Sym2.inductionOn with
  | _ x y =>
    let j : Ed q₀ := ⟨s(x,y),edgeSet_mono r₁.span.1 a⟩
    have e : q₀.tree.Adj x y := j.property
    have ne : v₁ j ≠ v₂ j := by
      change putTimes q₀ v₁ (label q₀ j) ≠ putTimes q₀ v₂ (label q₀ j) at h
      rwa [put_eq,put_eq] at h
    have tag : s(x.val,y.val) ∈ U := move j ne
    have sep : ¬q₀.order.R.Adj x y := fun f => ne ((r₁.atom j f).trans (r₂.atom j f).symm)
    intro v m
    rcases Sym2.mem_iff.mp m with rfl|rfl
    · exact singleton_endpoint r₁ e.symm (by rwa [Sym2.eq_swap]) (fun z => sep z.symm)
    exact singleton_endpoint r₁ e tag sep

include r₁ r₂ pr in
lemma stable_anchors (move : Moved q₀ U v₁ v₂) :
    let c := scene q₀ i v₁ t₀ U Y₀
    let c' := scene q₀ i v₂ t₀ U Y₀
    (∀ x, q₀.order.z x = x → c.L.anchor x = c'.L.anchor x) ∧
    (∀ x y, q₀.order.R.Adj x y → c.L.anchor x = c'.L.anchor x) := by
  obtain ⟨_,_,_,_,f⟩ := r₁.pay
  have u := variation r₁ r₂ move
  exact ⟨fun _ a => home_anchor pr f.gen u rfl a,fun _ _ a => block_anchor pr f.gen u rfl a⟩

end
end CoulombR12.Successive
