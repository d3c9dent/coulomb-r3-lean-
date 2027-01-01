import CoulombR12.Successive.Exterior

/-! Fix exactly the pins not yet integrated in the current section. -/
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

variable {S : Set (Ed q₀)}

/-- Larger ranks are integrated first. At the same parent depth a weak pin
precedes any marked one. Equal ranks can be broken in either order. -/
def rank (α : Orientation q₀) (root : H.verts) (U : Set (Sym2 (Fin n))) (j : Ed q₀) :=
  2*q₀.tree.dist root (α.father j) + if tagged U q₀ j then 0 else 1

def list (q : Branch H) (U : Set (Sym2 (Fin n))) (S : Set (Ed q)) :=
  {e | ∃ j ∈ S, j.val = e ∧ tagged U q j}
def low (q : Branch H) (U : Set (Sym2 (Fin n))) (S : Set (Ed q)) :=
  {e | ∃ j ∈ S, j.val = e ∧ ¬tagged U q j}

lemma down (a : Away α root) (j : Ed q₀) : Down q₀.tree root (α.father j) (α.child j) := by
  have m := j.property
  rw [α.names] at m
  exact ⟨(show q₀.tree.Adj _ _ from m).symm,a j⟩

lemma member (j : Ed q₀) :
    j.val ∈ list q₀ U S ∪ low q₀ U S ↔ j ∈ S := by
  constructor
  · rintro (⟨k,h,e,_⟩|⟨k,h,e,_⟩) <;> exact (show k = j from Subtype.ext e) ▸ h
  intro h
  by_cases m : tagged U q₀ j
  · exact .inl ⟨j,h,rfl,m⟩
  exact .inr ⟨j,h,rfl,m⟩

lemma ordered (a : Away α root)
    (r : ∀ j ∈ S, rank α root U j₁ ≤ rank α root U j)
    (m : Down q₀.tree root x y) (h : s(x,y) ∈ list q₀ U S ∪ low q₀ U S) :
    q₀.tree.dist root (α.father j₁) ≤ q₀.tree.dist root x := by
  let j : Ed q₀ := ⟨s(x,y),m.1⟩
  have u := r j ((member j).mp h)
  have p := down a j
  have t : x = α.father j := by
    rcases Sym2.eq_iff.mp (show s(x,y) = s(α.child j,α.father j) from α.names j) with w|w
    · have v := m.2
      rw [w.1,w.2] at v
      exact (v.not_ge p.2.le).elim
    exact w.1
  rw [t]
  unfold rank at u
  split_ifs at u <;> omega

structure Remaining (α : Orientation q₀) (U : Set (Sym2 (Fin n))) (root : H.verts)
    (m : Coordinates.Range.Mode H) (j₁ : Ed q₀) (S : Set (Ed q₀)) (v C₀ : ℝ)
    (v₁ v₂ : Times q₀) (y₁ y₂ : Phases (Ed q₀) × PhasePoint) : Prop where
  home : q₀.order.z root = root
  away : Away α root
  current : j₁ ∈ S
  tag : tagged U q₀ j₁
  order : ∀ j ∈ S, rank α root U j₁ ≤ rank α root U j
  scope : Exterior (list q₀ U S) (low q₀ U S) m
  base : ‖y₁.2-y₂.2‖ ≤ C₀*boxScaleP0 n v
  times : Moved q₀ U v₁ v₂
  fixed : ∀ j ∉ S, (v₁ j,y₁.1 j) = (v₂ j,y₂.1 j)

include r₁ in
lemma projection (tiny : w.p.nu < A.ψ/10^8)
    (r : Remaining α U root m j₁ S v C₀ v₁ v₂ y₁ y₂) :
    Projection q₀ U root (α.father j₁) (α.child j₁) (list q₀ U S) (low q₀ U S) v₁ v₂ y₁ y₂ v C₀ := by
  have step := down r.away j₁
  have a : s(α.father j₁,α.child j₁) ∈ list q₀ U S :=
    ⟨j₁,r.current,(α.names j₁).trans Sym2.eq_swap,r.tag⟩
  have l : ∀ e ∈ list q₀ U S, embedEdge H e ∈ U ∧ e ∈ q₀.tree.edgeSet := by
    rintro _ ⟨j,_,rfl,p⟩
    exact ⟨p,j.property⟩
  have w₁ (x y : H.verts) := ordered (x:=x) (y:=y) r.away r.order
  refine ⟨r.home,step,a,l,w₁,?_,r.base,?_,?_⟩
  · intro j h
    exact ⟨j,by_contra fun k => h (congrArg Prod.fst (r.fixed j k)),rfl,r.times j h⟩
  · intro j h
    exact congrArg Prod.snd (r.fixed j (mt (member j).mpr h))
  intro e
  exact safe r₁ tiny ⟨r₁.span.2.2,r₁.span.2.1,step,e,a,w₁⟩ l r.scope

end
end CoulombR12.Successive
