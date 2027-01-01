import CoulombR12.Jump.Error

/-! Small effective translations require a crossing. The discarded jump produces a separated direct hit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
attribute [local irreducible] Force.go
variable {F : RoughPin → Force T} {e : RoughPin} {h f b₀ : ℝ}

theorem same_side (u : Admits F e C h η δ) (hn : 0 < h)
    (b : signed h d)
    (l : side (e.1+d) e.1 h a) (r : side (e.1+f) e.1 h t)
    (aδ : δ ≤ |a-e.1|) (bδ : δ^6 < δ/C) (v : ‖kick F d f e‖ ≤ δ^6) :
    δ ≤ |t-a| ∧ (a ≤ e.1-h ∨ t ≤ e.1-h) := by
  have n : d ≠ f := by
    intro g
    subst f
    exact bδ.not_ge ((u.lower d b).trans v)
  rcases l with ⟨g,i⟩|⟨g,i⟩ <;> rcases r with ⟨j,k⟩|⟨j,k⟩
  · exact (n (by linarith)).elim
  · rw [abs_of_nonneg (show 0 ≤ a-e.1 by linarith)] at aδ
    exact ⟨le_trans (by linarith) (neg_le_abs _),Or.inr (by linarith)⟩
  · rw [abs_of_nonpos (show a-e.1 ≤ 0 by linarith)] at aδ
    exact ⟨le_trans (by linarith) (le_abs_self _),Or.inl (by linarith)⟩
  exact (n (by linarith)).elim

def dropped (P : Density T) (C h η δ : ℝ) := error P C h η + growth P*δ^6

theorem drop (P : Density T) (g : Admits F e C h η δ) (dp : 0 < δ)
    (hn : 0 ≤ h) (pn : 0 ≤ η) (cn : 0 ≤ C) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (i : side (e.1+d) e.1 h a) (l : side (e.1+f) e.1 h t) (z : PhasePoint)
    (v : ‖kick F d f e‖ ≤ δ^6) :
    dist (output P F e a z t) (P.move a t z) ≤ dropped P C h η δ := by
  have w := inside g dp
  have b := (transfer P g dp hn pn cn ha ht i l z).2
  refine (dist_triangle _ _ _).trans (add_le_add b ?_)
  have a₀ (y : PhasePoint) : dist (jump (kick F d f e) y) y ≤ δ^6 := by
    simp only [jump,dist_eq_norm,add_sub_cancel_left,Prod.norm_def,norm_zero,
      max_eq_right (norm_nonneg _)]
    exact v
  have c := ((P.move_lipschitz w ht).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (a₀ (P.move a e.1 z)) (growth_pos P).le)
  rw [P.move_comp ha w ht] at c
  exact c


end
end CoulombR12.Jump
