import CoulombR12.CoreShape.Step

/-! For two trivalent junctions a crossing must exist. After removing it there are exactly two alternatives, two return circuits or two more crossings. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreShape
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open SimpleGraph CoulombR3.Section3.TwoChords.CoreGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z i j : V} {S T : Finset V} {E A F : Finset (Sym2 V)}
    {e : Sym2 V}

structure Cubic (G : SimpleGraph V) (x y : V) : Prop where
  ne : x ≠ y
  left : G.degree x = 3
  right : G.degree y = 3
  only : ∀ z, 3 ≤ G.degree z → z = x ∨ z = y

lemma Cubic.forced (b : Cubic G x y) (h : Step G A x z E F) (p : n A x = 1) :
    z = y := by
  rcases b.only z h.arm.last with rfl|e
  · have := h.loop
    omega
  exact e

theorem crossing (a : Active G S) (f : Full G S) (b : Cubic G x y) :
    ∃ E F, Step G G.edgeFinset x y E F := by
  obtain ⟨z,E,F,h⟩ := take a f (Allowed.all G) b.left.ge (by rw [all_edges,b.left];decide)
  rcases b.only z h.arm.last with e|e
  · subst z
    have one := h.loop
    rw [all_edges,b.left] at one
    obtain ⟨z,I,J,k⟩ := take a f h.valid b.left.ge (by omega)
    have eq := b.forced k (by omega)
    subst z
    exact ⟨I,_,k.arm,k.arm.trace.sub,rfl,(Allowed.all G).sdiff k.arm k.arm.trace.sub⟩
  subst z
  exact ⟨E,F,h⟩

theorem last_cross (a : Active G S) (f : Full G S) (b : Cubic G x y)
    (u : Allowed G A) (p : n A x = 1) (q : n A y = 1) :
    Arm G x y A := by
  obtain ⟨z,E,F,h⟩ := take a f u b.left.ge (by omega)
  have eq := b.forced h p
  subst z
  obtain ⟨s,t⟩ := h.cross b.ne
  apply finish a f h
  intro i d
  rcases b.only _ d with e|e <;> subst i <;> omega

theorem remaining (a : Active G S) (f : Full G S) (b : Cubic G x y)
    (u : Allowed G A) (p : n A x = 2) (q : n A y = 2) :
    ∃ E F, (Step G A x x E F ∧ Arm G y y F) ∨
      (Step G A x y E F ∧ Arm G x y F) := by
  obtain ⟨z,E,F,h⟩ := take a f u b.left.ge (by omega)
  refine ⟨E,F,?_⟩
  rcases b.only z h.arm.last with e|e
  · subst z
    have ny := h.outside b.right.ge b.ne.symm b.ne.symm
    refine Or.inl ⟨h,final_loop a f h.valid b.right.ge (by omega) ?_⟩
    intro i d ne
    have eq := (b.only i d).resolve_right ne
    subst i
    have := h.loop
    omega
  subst z
  have ⟨s,t⟩ := h.cross b.ne
  exact Or.inr ⟨h,last_cross a f b h.valid (by omega) (by omega)⟩

theorem three (a : Active G S) (f : Full G S) (b : Cubic G x y) :
    ∃ E A F H, Step G G.edgeFinset x y E A ∧
      ((Step G A x x F H ∧ Arm G y y H) ∨ (Step G A x y F H ∧ Arm G x y H)) := by
  obtain ⟨E,A,h⟩ := crossing a f b
  have ⟨p,q⟩ := h.cross b.ne
  rw [all_edges,b.left] at p
  rw [all_edges,b.right] at q
  obtain ⟨F,H,k⟩ := remaining a f b h.valid (by omega) (by omega)
  exact ⟨E,A,F,H,h,k⟩

end
end CoulombR12.CoreShape
