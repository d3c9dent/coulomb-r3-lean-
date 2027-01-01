import CoulombR12.Lag.Physical

/-! The initial contribution to the ordinary physical weight, including the cap at speed one. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

theorem money (x : Dates.Ready D b₀ w.p Λ d M P) (p : LocalEdge P) :
    Dates.mass B b₀ p = P.totalWeight p.left p.right B.T b₀.A :=
  P.pulseWeightMeasure_real_univ _ _ x.setup.h0 p.property.2
    (regular p x.setup.h0 le_rfl).pos B.hT b₀.tp b₀.ap x.setup.n₃ x.stop

theorem floor (x : Dates.Ready D b₀ w.p Λ d M P) (p : LocalEdge P)
    (h : p.initialScale ≤ P.N^(-(1/7:ℝ))) (big : b₀.A * Real.log P.N ≤ H) :
    1 ≤ H*P.N*Dates.mass B b₀ p*p.initialScale^4 := by
  have s := x.setup
  have hr := (regular p s.h0 le_rfl).pos
  have np := P.hN
  have a := mul_pos b₀.ap (log_pos_of_three_le s.n₃)
  have hp := a.trans_le big
  have rp := hr 0 (left_mem_Icc.mpr x.date.le)
  have qp := s.pos p
  have l : P.r p.left p.right 0 ≤ p.initialScale := by
    have c : p.initialScale < 1 := h.trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [s.n₃]) (by norm_num))
    unfold LocalEdge.initialScale GroupSystem.qScale at c ⊢
    rw [min_eq_right (lt_of_not_ge (fun g => c.not_ge (le_min le_rfl g))).le]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have z : 0 ≤ P.W_int p.left p.right (Icc 0 P.t₁) := by
    unfold GroupSystem.W_int
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Icc
    intro t ht
    have k : 0 < P.r p.left p.right t := hr t ht
    unfold GroupSystem.qScale
    positivity
  have i := mul_nonneg (inv_nonneg.mpr (blockLen_pos B.hT s.n₃).le)
    (P.I_int_nonneg p.left p.right (Icc 0 P.t₁))
  have b : (b₀.A * Real.log P.N)⁻¹ * (P.N * p.initialScale^4)⁻¹ ≤ Dates.mass B b₀ p := by
    rw [money x,P.pulseWeight_total_formula p.left p.right s.h0 p.property.2 hr B.hT s.n₃ x.stop]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr a.le)
    refine le_trans ?_ ((le_add_of_nonneg_right i).trans (le_add_of_nonneg_right z))
    apply inv_anti₀ (mul_pos (mul_pos np (sq_pos_of_pos rp)) (sq_pos_of_pos qp))
    change P.N * P.r p.left p.right 0 ^ 2 * p.initialScale ^ 2 ≤ _
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le l 2) np.le)
      (sq_nonneg _)).trans_eq (by ring)
  have y : H⁻¹ * (P.N * p.initialScale^4)⁻¹ ≤ Dates.mass B b₀ p :=
    (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hp a).mpr big) (by positivity)).trans b
  rw [← mul_inv,inv_le_iff_one_le_mul₀ (by positivity)] at y
  exact y.trans_eq (by ring)


end
end CoulombR12.CycleMix
