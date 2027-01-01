import CoulombR12.Route.Children

/-! Both free terminal children, with arbitrary parents not downstream of either terminal edge. This includes a shared parent. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}

namespace Frame
variable (d : Frame V a T)

open Returns
attribute [local irreducible] Density.move Force.go
variable {P : Density T}

structure Split (v w i j : V) : Prop where
  left : d.edge v i
  right : d.edge w j
  lr : ¬ d.under i j
  rl : ¬ d.under j i

theorem different (b : d.Split v w i j) : i ≠ j := by
  rintro rfl
  exact b.lr (treePath d.G d.tree d.root i).end_mem_support

theorem parents (b : d.Split v w i j) (p : V → RoughPin) (e : RoughPin × RoughPin) :
    d.run (replace i j p e) v = d.run p v ∧ d.run (replace i j p e) w = d.run p w := by
  have l := d.increasing b.left
  have r := d.increasing b.right
  exact ⟨d.unchanged p e (fun h => by have := d.shallow h; omega)
      (fun h => b.rl (d.off h b.left)),
    d.unchanged p e (fun h => b.lr (d.off h b.right))
      (fun h => by have := d.shallow h; omega)⟩

theorem visits (h : d.B = Window.canonical P) (b : d.Split v w i j)
    (fi : d.g.force i = 0) (fj : d.g.force j = 0)
    (a₁ : e.1.1 ∈ Icc 0 T) (a₂ : e.2.1 ∈ Icc 0 T)
    (u₁ : ‖e.1.2.2‖ ≤ R) (u₂ : ‖e.2.2.2‖ ≤ R)
    (z : d.Meet (replace i j p e) i j D η) :
    e ∈ Fork.visits P (d.path P p v) (d.path P p w) R η := by
  obtain ⟨t,ht,z⟩ := z.2.2
  obtain ⟨l,r⟩ := d.parents b p e
  have f := d.lift h b.left fi (by rwa [left]) ht l
  have g := d.lift h b.right fj (by rwa [right (d.different b)]) ht r
  rw [left] at f
  rw [right (d.different b)] at g
  refine ⟨t,⟨⟨a₁,norm_nonneg _,u₁⟩,⟨a₂,norm_nonneg _,u₂⟩⟩,ht,?_⟩
  rw [f,g,←dist_eq_norm] at z
  exact z

end Frame

end
end CoulombR12.Route
