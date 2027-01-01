import CoulombR12.Rectangular.Form
import CoulombR12.Shooting.Symplectic

/-! A large column exists in coordinates adapted to the launch curve. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

/-- The three velocity coordinates and the two time coordinates, with
the velocity measured relative to the launch curve. -/
abbrev Axis := Option (Option (Fin 3))

def vector (B : R3 →L[ℝ] R3) (y j : R3) : Axis → R3
  | none => j
  | some none => y
  | some (some i) => B (axis i)

lemma pair_form (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (w : R3) :
    ‖w‖^2 = ⟪blockA P a t z w,(dFlow P a t z (0,w)).2⟫ -
      ⟪(dFlow P a t z (w,0)).2,blockB P a t z w⟫ := by
  have i := Shooting.symplectic P ha ht z (w,0) (0,w)
  change _ = ⟪w,w⟫ - ⟪(0:R3),0⟫ at i
  rw [real_inner_self_eq_norm_sq,inner_zero_left,sub_zero] at i
  exact i.symm

lemma bound_pair (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (w : R3) : ‖w‖^2 ≤ ‖blockA P a t z w‖ * (growth P * ‖w‖) +
      (growth P * ‖w‖) * ‖blockB P a t z w‖ := by
  let h := (dFlow P a t z (0,w)).2
  let k := (dFlow P a t z (w,0)).2
  have i : ‖h‖ ≤ growth P * ‖w‖ := by
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
      (norm_snd_le _).trans (dFlow_bound P ha ht z (0,w))
  have l : ‖k‖ ≤ growth P * ‖w‖ := by
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using
      (norm_snd_le _).trans (dFlow_bound P ha ht z (w,0))
  rw [pair_form P ha ht z w,sub_eq_add_neg]
  refine add_le_add ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_))
    ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left i (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right l (norm_nonneg _)

theorem pivot (P : Density T) (L : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint,
    ∀ w : R3, ‖w‖ ≤ L → p^(0.001:ℝ) ≤ ‖w‖ → ∀ j : R3, ∃ i : Axis,
    p^(0.002:ℝ) ≤ ‖vector (blockB P a t z) (blockA P a t z w) j i‖ := by
  filter_upwards [scale_small (by norm_num : (0.001:ℝ) < 0.002) (growth P * (1+3*L)) zero_lt_one,
    self_mem_nhdsWithin] with p m h a ha t ht z w le lo j
  have pp : 0 < p := h
  have wp := (Real.rpow_pos_of_pos pp _).trans_le lo
  have gp := growth_pos P
  by_contra! no
  have x : ‖blockA P a t z w‖ ≤ p^(0.002:ℝ) := (no (some none)).le
  have b := extend_axis (blockB P a t z) (r:=p^(0.002:ℝ))
    (fun i => (no (some (some i))).le) w
  have d := (bound_pair P ha ht z w).trans (add_le_add
    (mul_le_mul_of_nonneg_right x (by positivity))
    (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left le (by positivity)))
      (by positivity)))
  rw [one_mul] at m
  have e := mul_lt_mul_of_pos_right (m.trans_le lo) wp
  linarith only [e,d]

end
end CoulombR12.Wide
