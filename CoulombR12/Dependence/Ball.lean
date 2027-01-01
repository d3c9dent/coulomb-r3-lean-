import CoulombR12.Dependence.Flow

/-! Confinement in one compact ball on each interval of field control. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

def Supported (f : PhasePoint → ℝ) (R : ℝ) := ∀ z, f z ≠ 0 → ‖z‖ ≤ R

def velocity (P : Density T) (R : ℝ) := R + ceiling P*T
def radius (P : Density T) (R : ℝ) :=
  max P.c₀ (max (velocity P R) (R + velocity P R*T))

lemma initial_radius (P : Density T) (tn : 0 ≤ T) (R : ℝ) : R ≤ radius P R :=
  (le_add_of_nonneg_right (mul_nonneg (pos P).le tn)).trans
    ((le_max_left (velocity P R) _).trans (le_max_right _ _))

lemma Prefix.vel (q : Prefix P Q θ t) (h : Supported (Q.f 0) R)
    (hs : s ∈ Icc 0 t) (nz : Q.f s z ≠ 0) : ‖z.2‖ ≤ velocity P R := by
  have o := q.sub (left_mem_Icc.mpr q.time.1)
  have i := q.sub hs
  have j := h (Q.move s 0 z) (by rw [Q.move_conserves i o];exact nz)
  have u := Q.vel_step i o i z
  rw [Q.move_self i] at u
  have v : ‖z.2-(Q.move s 0 z).2‖ ≤ ceiling P*s := by
    rw [u]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ceiling P) ?_).trans_eq
      (by rw [sub_zero,abs_of_nonneg hs.1])
    intro r hr
    have a := uIcc_subset_Icc (left_mem_Icc.mpr q.time.1) hs (uIoc_subset_uIcc hr)
    exact (q.close r a).force (q.inside a) (q.small r a) _
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add v ((norm_snd_le _).trans j)).trans ?_)
  rw [add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (q.inside hs).2 (pos P).le)

lemma Prefix.support (q : Prefix P Q θ t) (h : Supported (Q.f 0) R)
    (hs : s ∈ Icc 0 t) : Supported (Q.f s) (radius P R) := by
  intro z nz
  have o := q.sub (left_mem_Icc.mpr q.time.1)
  have i := q.sub hs
  have j := h (Q.move s 0 z) (by rw [Q.move_conserves i o];exact nz)
  have e := q.vel h hs nz
  have u := Q.pos_step i o i z
  rw [Q.move_self i] at u
  have v : ‖z.1-(Q.move s 0 z).1‖ ≤ velocity P R*s := by
    rw [u]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=velocity P R) ?_).trans_eq
      (by rw [sub_zero,abs_of_nonneg hs.1])
    intro r hr
    have a := uIcc_subset_Icc (left_mem_Icc.mpr q.time.1) hs (uIoc_subset_uIcc hr)
    exact q.vel h a (z:=Q.move s r z) (by rw [Q.move_conserves i (q.sub a)]; exact nz)
  rw [Prod.norm_def]
  refine le_max_of_le_right (max_le (le_max_of_le_right ?_) (le_max_of_le_left e))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add v ((norm_fst_le _).trans j)).trans ?_)
  rw [add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (q.inside hs).2 ((norm_nonneg _).trans e))

end
end CoulombR12.Dependence
