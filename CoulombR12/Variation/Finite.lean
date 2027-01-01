import CoulombR12.Variation.Difference
import CoulombR12.Variation.Separation

/-! A quantitative global lower Lipschitz estimate, also for reversed launches. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

def X (P : Density T) (a b : ℝ) (x v : R3) := (P.move a b (x,v)).1

theorem forward (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ b-a) (x v w : R3) :
    (S-(b-a))*dist v w ≤ scale P d * dist (X P a b x v) (X P a b x w) := by
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans (hb.trans sT)⟩
  have k := (difference P ha h (hb.trans sT) x v w).separated hb sT q d0 h₀
  dsimp only at k
  rw [P.move_self n,P.move_self n] at k
  rw [dist_eq_norm,dist_eq_norm]
  exact k

def reverseScale (P : Density T) (d : ℝ) := growth P * max T (scale P d*growth P)

lemma backstep (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ b-a) (z y : PhasePoint)
    (e : (P.move a b z).1 = (P.move a b y).1) :
    (S-(b-a))*dist (P.move a b z).2 (P.move a b y).2 ≤
      reverseScale P d * dist z.1 y.1 := by
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans (hb.trans sT)⟩
  have r : b ∈ Icc 0 T := ⟨ha.trans h.le,hb.trans sT⟩
  have t := r.1.trans r.2
  have k := forward ha h hb sT q d0 h₀ z.1 z.2 y.2
  have g : dist (X P a b z.1 z.2) (X P a b z.1 y.2) ≤ growth P * dist z.1 y.1 := by
    have p := Exceptional.move_bound P n r y (z.1,y.2)
    change dist (P.move a b z).1 (P.move a b (z.1,y.2)).1 ≤ _
    rw [e]
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm y.1] at p
    exact (le_max_left ..).trans p
  have u := k.trans (mul_le_mul_of_nonneg_left g (scale_pos P d t).le)
  have m := Exceptional.move_bound P n r z y
  rw [Prod.dist_eq,Prod.dist_eq] at m
  let Δ := S-(b-a)
  have p : 0 ≤ Δ := by unfold Δ;linarith
  apply (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans m) p).trans
  rw [mul_left_comm,mul_max_of_nonneg _ _ p,reverseScale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (growth_pos _).le
  apply max_le
  · exact mul_le_mul_of_nonneg_right
      (le_max_of_le_left (by unfold Δ;linarith)) dist_nonneg
  · rw [← mul_assoc] at u
    exact u.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

lemma backward (ha : 0 ≤ a) (h : a < b) (hb : b ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) (d0 : 0 < d) (h₀ : d ≤ b-a) (x v w : R3) :
    (S-(b-a))*dist v w ≤ reverseScale P d * dist (X P b a x v) (X P b a x w) := by
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans (hb.trans sT)⟩
  have r : b ∈ Icc 0 T := ⟨ha.trans h.le,hb.trans sT⟩
  have k := backstep ha h hb sT q d0 h₀ (P.move b a (x,v)) (P.move b a (x,w))
    (by rw [P.move_comp r n r,P.move_comp r n r,P.move_self r,P.move_self r])
  rw [P.move_comp r n r,P.move_comp r n r,P.move_self r,P.move_self r] at k
  exact k

end
end CoulombR12.Variation
