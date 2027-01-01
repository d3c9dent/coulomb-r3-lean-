import CoulombR12.Jump.Reduction
import CoulombR12.Jump.Tail

/-! On a crossing, recover the initial phase from the earlier side of the pin. The available comparison can come from either vertex. -/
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

theorem earlier (g : Admits F e C h η δ) (dp : 0 < δ) (hn : 0 ≤ h) (s : ℝ) (l : s ≤ e.1-h) :
    ∫ u in Icc 0 s, ‖(F e).g u‖ ≤ C*h := by
  have i : Icc 0 s ⊆ {u ∈ Icc 0 T | h ≤ |u-e.1|} := by
    intro u hu
    have q := g.inside
    refine ⟨⟨hu.1,?_⟩,le_trans (by linarith [hu.2]) (neg_le_abs _)⟩
    linarith [hu.1,hu.2,q.1,q.2]
  exact (setIntegral_mono_set (((F e).int.mono_set (show {u ∈ Icc 0 T | h ≤ |u-e.1|} ⊆ Icc 0 T from fun _ b => b.1)).norm)
    (Eventually.of_forall fun _ => norm_nonneg _) i.eventuallySubset).trans g.tail

def margin (P : Density T) (C h η δ : ℝ) := (dropped P C h η δ + C*h)*growth P

def padded (K : Set PhasePoint) (r : ℝ) (z : PhasePoint) := closedBall z r ⊆ K

theorem recover {K : Set PhasePoint} (g : Admits F e C h η δ) (dp : 0 < δ)
    (hn : 0 ≤ h) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (l : a ≤ e.1-h ∨ t ≤ e.1-h)
    (d₁ : padded K (margin P C h η δ) ((reverse (F e)).go P a 0 z))
    (d₂ : padded K (margin P C h η δ) (output P F e a z 0))
    (m : dist (output P F e a z t) (P.move a t z) ≤ dropped P C h η δ) :
    P.move a 0 z ∈ K := by
  have w := inside g dp
  have o := left_mem_Icc.mpr (ha.1.trans ha.2)
  rcases l with l|l
  · apply d₁
    rw [mem_closedBall,dist_comm]
    have i : ∫ u in Icc 0 a, ‖(reverse (F e)).g u‖ ≤ C*h := by
      simpa only [reverse,norm_neg] using earlier g dp hn a l
    exact (tail_bound P _ ha z z i).trans (mul_le_mul_of_nonneg_right
      (add_le_add ((dist_self z).trans_le (dist_nonneg.trans m)) le_rfl) (growth_pos P).le)
  apply d₂
  rw [mem_closedBall,dist_comm]
  have j := tail_bound P (F e) ht (output P F e a z t) (P.move a t z) (earlier g dp hn t l)
  rw [P.move_comp ha ht o,output,Force.go_comp _ _ w ht o] at j
  exact j.trans (mul_le_mul_of_nonneg_right (add_le_add m le_rfl) (growth_pos P).le)


end
end CoulombR12.Jump
