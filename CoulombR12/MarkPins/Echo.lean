import CoulombR12.MarkPins.Block

/-! The true mark and the two independently reconstructed phases give a forecast or a slow shell. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move
open Marks (wide mark speed gap cutoff)
variable {N : ℝ}

structure Echo (F : FlowData a T) (J : Set PhasePoint) (N ψ Q P u : ℝ)
    (z e : PhasePoint) : Prop where
  time : u ∈ Icc 0 T
  space : ∃ x ∈ J, ∃ y ∈ J, mark F.base N ψ x y ∧ Q ≤ speed N x y ∧
    dist (child F u z e) x ≤ P ∧ dist z y ≤ P

namespace Echo
variable {e : PhasePoint} (h : Echo F J N ψ Q P u z e)
include h

lemma alternative (np : 0 < N) (qp : 0 < Q) (l : wide N ψ Q ≤ P) :
    Q ≤ cutoff N ψ ∨ signal F J P (child F u z e) z := by
  obtain ⟨x,i,y,j,m,q,b,c⟩ := h.space
  rcases m with r|⟨_,_,t,s,a,f,d⟩
  · exact Or.inl (q.trans r)
  exact Or.inr ⟨x,y,⟨i,j,s,f.1,t,a.1,d,
    (Initial.measured (F:=F) (z:=(x,y)) f np qp q).trans l,
    (Initial.measured (F:=F) (z:=(x,y)) a np qp q).trans l⟩,b,c⟩

lemma speed_low (big : cutoff N ψ < Q) :
    Q ≤ 4*(P + growth F.toDensity * ‖e‖ + P) := by
  obtain ⟨x,i,y,j,m,q,b,c⟩ := h.space
  have d : speed N x y / 2 ≤ gap x y := (m.resolve_left (big.trans_le q).not_ge).2.1
  have a : dist (child F u z e) z ≤ growth F.toDensity * ‖e‖ := by
    have p := (F.toDensity.move_lipschitz h.time F.origin).dist_le_mul
      (F.toDensity.move 0 u (child F u z e)) (F.toDensity.move 0 u z)
    rw [F.toDensity.inverse_move F.origin h.time,F.toDensity.inverse_move F.origin h.time,
      child_dist F z e h.time] at p
    exact p
  have g : gap x y ≤ dist x y + dist x y := by
    rw [Prod.dist_eq,dist_eq_norm x.1,dist_eq_norm x.2]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  have f : dist x y ≤ P + growth F.toDensity * ‖e‖ + P :=
    (dist_triangle x z y).trans (add_le_add ((dist_triangle x (child F u z e) z).trans
      (add_le_add (by rwa [dist_comm]) a)) c)
  linarith only [d,g,q,f]

lemma velocity (big : cutoff N ψ < Q) (rp : 0 < r) (a : P ≤ r)
    (f : 16*growth F.toDensity*r ≤ Q) (b : ‖e.1‖ ≤ P) : r < ‖e.2‖ := by
  by_contra! l
  have v : ‖e‖ ≤ r := (Prod.norm_def e).trans_le (max_le (b.trans a) l)
  have m := mul_le_mul_of_nonneg_left v (growth_pos F.toDensity).le
  have n := le_mul_of_one_le_left rp.le (growth_one F.toDensity (Initial.ends F))
  linarith only [h.speed_low big,f,a,m,n,rp]

end Echo

end
end CoulombR12.MarkPins
