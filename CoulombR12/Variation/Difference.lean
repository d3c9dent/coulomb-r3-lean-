import CoulombR12.Variation.Jacobi
import CoulombR12.Variation.Line

/-! The comparison applies to finite differences without spatial localization. -/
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

/-- The point supplied by the scalar mean value theorem may depend on the
trial correction. No single effective Jacobian is postulated. -/
lemma chord_bound (P : Density T) (ht : t ∈ Icc 0 T) (x y w : R3) :
    m P t (x-y+w) ≤ ⟪x-y + (2:ℝ) • w,selfField P.f t x-selfField P.f t y⟫ + P.M*‖w‖^2 := by
  let g := line 0 y (x-y)
  let e := x-y+(2:ℝ) • w
  let q (r : ℝ) := ⟪e,selfField P.f t (g r)⟫
  let D (r : ℝ) := ⟪e,P.J t (g r) (x-y)⟫
  have h (r : ℝ) : HasDerivAt q (D r) r := by
    have i := (P.de _ ht (g r)).comp_hasDerivAt r (line_deriv 0 y (x-y) r)
    simpa only [inner_zero_left,add_zero] using! (hasDerivAt_const r e).inner ℝ i
  obtain ⟨r,_,k⟩ := exists_hasDerivAt_eq_slope q D zero_lt_one
    (fun s _ => (h s).continuousAt.continuousWithinAt) (fun s _ => h s)
  have a : g 1 = x := by simp [g,line]
  have b : g 0 = y := by simp [g]
  simp only [q,a,b,sub_zero,div_one,← inner_sub_right] at k
  change _ ≤ ⟪e,_⟫+_
  rw [← k]
  exact adverse P ht _ _ _

theorem difference (P : Density T) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ T)
    (x v w : R3) :
    let X := fun t => P.move a t (x,v)
    let Y := fun t => P.move a t (x,w)
    Flight P (fun t => (X t).1-(Y t).1) (fun t => (X t).2-(Y t).2)
      (fun t => selfField P.f t (X t).1 - selfField P.f t (Y t).1) a b := by
  intro X Y
  have n : a ∈ Icc 0 T := ⟨ha,h.le.trans hb⟩
  have e : b ∈ Icc 0 T := ⟨ha.trans h.le,hb⟩
  have i : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have d (t) (ht : t ∈ Icc a b) (z : PhasePoint) :=
    (Shooting.move_deriv P n (i ht) z).mono i
  refine ⟨ha,h,hb,by simp [X,Y,P.move_self n],
    fun t ht => HasDerivWithinAt.sub (d _ ht (x,v)).fst (d _ ht (x,w)).fst,
    fun t ht => HasDerivWithinAt.sub (d _ ht (x,v)).snd (d _ ht (x,w)).snd,
    (((P.rhs_cont a (x,v)).snd).sub (P.rhs_cont a (x,w)).snd).mono i,?_,?_,
    fun _ ht k => chord_bound P (i ht) _ _ k⟩
  · have m := Exceptional.move_bound P n e (x,v) (x,w)
    have q := (le_max_right _ _).trans m
    simpa only [X,Y,P.move_self n,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,
      dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)] using q
  have m := Exceptional.move_bound P e n (X b) (Y b)
  unfold X Y at *
  rw [P.move_comp n e n,P.move_comp n e n] at m
  simpa only [Prod.dist_eq,P.move_self n,dist_self,max_eq_right dist_nonneg,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)] using m

end
end CoulombR12.Variation
