import CoulombR12.TargetDetails.Equation

/-! Uniform position and Lipschitz control when the comparison flight is initialized with u instead of x′. The reference time may be either endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TargetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left)
variable {T R M N Q p c d a b r q h k L ε A : ℝ}
  {f : R3 →L[ℝ] ℝ} {B B' X X' P : R3 →L[ℝ] R3} {j v j' u w w' g x y : R3}
set_option synthInstance.maxSize 8192

open CoulombR3.Section2.Background Exceptional.Application
attribute [local irreducible] Density.move
variable {m n : ℕ} {G s t : ℝ} {S : GroupSystem m} {i : Fin m} {D : Density T}

def err (D : Density T) (S : GroupSystem m) (i : Fin m) (a : ℝ) (t : ℝ) :=
  S.x i t - (D.move a t (corrected S i a)).1

def cost (D : Density T) (G : ℝ) (m n : ℕ) := (price G m n + G)*growth D

theorem phase_bound (h : Application.Group D S G) (gn : 0 ≤ G) (o : Occ S n)
    (sub : Icc a b ⊆ S.J) (clear : Disjoint (Icc a b) (closeTimes S i))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖state S i t - D.move s t (corrected S i s)‖ ≤ cost D G m n * quarter S.N := by
  have m₁ := sub.trans h.dates
  have pn : 0 ≤ price G m n * quarter S.N := by
    have := S.hN
    unfold price quarter
    positivity
  have e := Application.compare m₁ pn (h.defect gn o sub clear) hs ht
  have d : dist (D.move s t (state S i s)) (D.move s t (corrected S i s)) ≤
      growth D * (G*quarter S.N) :=
    ((D.move_lipschitz (m₁ hs) (m₁ ht)).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (initial h gn i (sub hs)) (growth_pos D).le)
  rw [dist_eq_norm] at d
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add e d).trans_eq (by unfold cost;ring))

theorem corrected_bounds (h : Application.Group D S G) (gn : 0 ≤ G) (o : Occ S n)
    (sub : Icc a b ⊆ S.J) (clear : Disjoint (Icc a b) (closeTimes S i))
    (hs : s ∈ Icc a b) :
    (∀ t ∈ Icc a b, ‖err D S i s t‖ ≤ cost D G m n * quarter S.N) ∧
    ∀ t ∈ Icc a b, ∀ r ∈ Icc a b,
      ‖err D S i s t - err D S i s r‖ ≤ cost D G m n * quarter S.N * |t-r| := by
  have e := fun t (ht : t ∈ Icc a b) => phase_bound h gn o sub clear hs ht
  refine ⟨fun t ht => (norm_fst_le _).trans (e t ht),?_⟩
  intro t ht r hr
  have c := sub.trans h.dates
  have j := uIcc_subset_Icc hr ht
  rw [err,err,sub_sub_sub_comm,S.hx_int i _ (sub hr) _ (sub ht),D.pos_step (c hs) (c hr) (c ht)]
  rw [←intervalIntegral.integral_sub ((S.hv_cont i).mono (j.trans sub)).intervalIntegrable
    ((D.curve_cont s (corrected S i s)).snd.intervalIntegrable r t)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun u hu => (norm_snd_le _).trans (e u (j (uIoc_subset_uIcc hu)))

end
end CoulombR12.TargetDetails
