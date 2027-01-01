import CoulombR12.CycleShift.Tree
import CoulombR3.Section3.SpreadCable

/-! Position error of the closing chord depends on its own diameter and only the bridges on its path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleShift
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Sync PinMoment Repeat TreeVolume Restoration
open CycleVisit (coast gain gp)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {n : ℕ} {P : GroupSystem n} {a T s t W C x r : ℝ}
    {F : FlowData a T} {i : Fin n} {Z : PhasePoint}

open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {o u v y z : V}
  {tree : G.IsTree} {f : V → Fin n} {X : V → PhasePoint} {l : ℕ} {U : ℝ}

def NearPath (F : FlowData a T) (P : GroupSystem n) (f : V → Fin n) (X : V → PhasePoint)
    (tree : G.IsTree) (o u v : V) (t U x : ℝ) :=
  ∀ y (h : 0 < G.dist o y), s(y,treeParent G tree o y h) ∈ (treePath _ tree u v).edges →
    ∃ s ∈ Icc (-a) P.t₁, |t-s| ≤ U ∧
      ‖sep F P (f y) (X y) s - sep F P (f (treeParent G tree o y h))
        (X (treeParent G tree o y h)) s‖ ≤ x

theorem closespread (ph : Physical P) (e : P.t₁ ≤ T)
    (b : Tame F P f X W) (tm : t ∈ Icc (-a) P.t₁)
    (h : NearPath F P f X tree o u v t U x) (up : 0 ≤ U) (wn : 0 ≤ W) (xn : 0 ≤ x)
    (sm : Fintype.card V ≤ l) :
    ‖(sep F P (f u) (X u) t).1 - (sep F P (f v) (X v) t).1‖ ≤
      l * (W*U+x+W*U) := by
  let g (y : V) (s : ℝ) := (sep F P (f y) (X y) s).1
  have d (y : V) (s : ℝ) (hs : s ∈ Icc (-a) P.t₁) (m : |t-s| ≤ U) :
      ‖g y t - g y s‖ ≤ W*U :=
    (sliding ph e (b y) hs tm).trans (mul_le_mul_of_nonneg_left m wn)
  have r₁ : ∀ y z, s(y,z) ∈ (treePath _ tree u v).edges →
      ‖g y t - g z t‖ ≤ W*U+x+W*U := by
    refine Spread.orient_step (f:=fun y => g y t) (o:=o) (tree:=tree)
      (u:=u) (v:=v) ?_
    intro y k m
    obtain ⟨s,hs,i,e⟩ := h y k m
    exact Spread.step_close (d y s hs i) (d _ s hs i) ((norm_fst_le _).trans e)
  have u₁ := Spread.cable _ _ r₁
  rw [treePath_length] at u₁
  have lt : (↑(G.dist u v) : ℝ) ≤ l :=
    by exact_mod_cast (VelocityTest.path_short tree u v).le.trans sm
  exact u₁.trans (mul_le_mul_of_nonneg_right lt (by positivity))

end
end CoulombR12.CycleShift
