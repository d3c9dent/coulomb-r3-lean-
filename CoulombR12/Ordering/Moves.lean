import CoulombR12.Ordering.Options
import CoulombR12.Ordering.Stopped

/-! Read the index and the exact check for any recorded removal. Heavy removals, other than the one specified in advance, must be synchronized. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

variable {m₀ : Mode H} {q : Branch H} {j₀ : Sym2 H.verts}
    {C : Finset (Sym2 H.verts)} {v₀ : Sym2 (Fin n)}
    {req : Pins.Request n} {τ : Pins.Times n}

theorem read {V : Set (Fin n)} {L : Layout V} {R : SimpleGraph V} {q : Replay.Rates V}
    {Z : Finset (Sym2 V)} {l : List (Replay.Move V)} {t : Replay.Move V}
    (h : Book L R q Z i l j) (m : t ∈ l) :
    ∃ r, i ≤ r ∧ r < j ∧ ∃ Y, Check L R q r Y t := by
  induction h with
  | nil => simp at m
  | @cons i j a l h _ p ih =>
    rcases List.mem_cons.mp m with e|v
    · subst t
      exact ⟨i,le_rfl,by have := p.length; omega,_,h⟩
    obtain ⟨r,s,u,z⟩ := ih v
    exact ⟨r,by omega,u,z⟩

theorem move_of_mem {V : Type} [DecidableEq V] {l : List (Replay.Move V)} {e : Sym2 V} (h : e ∈ covered l) :
    ∃ a ∈ l, e ∈ a.edges := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases Finset.mem_union.mp h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨b,m,t⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ m,t⟩

namespace Generated
variable (g : Generated w B A k i hn hc c)
include g

theorem invoice {t : Replay.Move H.verts} (m : t ∈ c.moves) :
    ∃ j < w.J, ∃ Y, Check c.blank c.R (price w B A k i H c.forest hn hc) j Y t := by
  obtain ⟨r,_,h,b⟩ := read (g.record.full.book rfl g.sound.blank.rooted) m
  exact ⟨r,h.trans_le g.sound.drop.len,b⟩

theorem batch (m : Replay.Move.group C ∈ c.moves) :
    ∃ j < w.J, ∀ e ∈ C, ∃ E, Moments.Chord B A (Scales.lo w i j) H hn hc E e ∧
      spine c.forest E e ∧ E.card ≤ k := by
  obtain ⟨j,t,_,h⟩ := g.invoice m
  exact ⟨j,t,h⟩

theorem omitted (e : Sym2 H.verts) (h : e ∈ c.π.omitted) (ne : c.π.middle ≠ some e)
    (np : 1 ≤ P.N) :
    cost B A H hn hc e ≤ P.N^(Scales.maximum w) ∨
      ∃ C, Replay.Move.group C ∈ c.moves ∧ e ∈ C := by
  have inList : e ∈ covered c.moves := by
    simp only [Order.moves,covered_append,Finset.mem_union]
    rcases Finset.mem_union.mp h with b|b
    · exact .inl b
    exact .inr ((Finset.mem_union.mp b).resolve_left (fun t => ne (by simpa using t)))
  obtain ⟨t,mt,z⟩ := move_of_mem inList
  obtain ⟨j,_,Y,f⟩ := g.invoice mt
  have g' := Scales.greatest w i j
  obtain ⟨ap,ab,_⟩ := Scales.bounds w i j
  cases t with
  | weak x =>
    rw [Finset.mem_singleton.mp z]
    exact .inl (le_trans f (Real.rpow_le_rpow_of_exponent_le np
      (by linarith : -Scales.lo w i j ≤ Scales.maximum w)))
  | ordinary x v =>
    rw [Finset.mem_singleton.mp z]
    exact .inl (le_trans f.1 (Real.rpow_le_rpow_of_exponent_le np g'))
  | group C => exact .inr ⟨C,mt,z⟩

end Generated

end
end CoulombR12.Ordering
