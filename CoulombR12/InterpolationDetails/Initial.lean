import CoulombR12.InterpolationDetails.Start

/-! The initial weight pays for the product N w Q⁴ at every occupied scale of an actual history. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

/-- The initial term retained in CycleMix.floor, now for every 0<Q≤1. -/
theorem all_scales (y : History D w b₀ Λ d M P) (p : LocalEdge P) :
    1 ≤ ((2*B.C0)^2*(b₀.A * Real.log P.N))*P.N*Dates.mass B b₀ p*p.initialScale^4 := by
  have x := y.data
  have s := x.setup
  have hr := (regular p s.h0 le_rfl).pos
  have np := P.hN
  have a := mul_pos b₀.ap (log_pos_of_three_le s.n₃)
  have rp := hr 0 (left_mem_Icc.mpr x.date.le)
  have qp := s.pos p
  have l := start y p
  have cp := one_pos.trans_le B.hC0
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
  have b : (b₀.A * Real.log P.N)⁻¹ * (P.N * (2*B.C0)^2 * p.initialScale^4)⁻¹ ≤ Dates.mass B b₀ p := by
    rw [money x,P.pulseWeight_total_formula p.left p.right s.h0 p.property.2 hr B.hT s.n₃ x.stop]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr a.le)
    refine le_trans ?_ ((le_add_of_nonneg_right i).trans (le_add_of_nonneg_right z))
    apply inv_anti₀ (mul_pos (mul_pos np (sq_pos_of_pos rp)) (sq_pos_of_pos qp))
    change P.N * P.r p.left p.right 0 ^ 2 * p.initialScale ^ 2 ≤ _
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le l 2) np.le)
      (sq_nonneg _)).trans_eq (by ring)
  rw [← mul_inv,inv_le_iff_one_le_mul₀ (by positivity)] at b
  exact b.trans_eq (by ring)

theorem uncut (y : History D w b₀ Λ d M P) (p : LocalEdge P)
    (major : (2*B.C0)^2*(b₀.A * Real.log P.N) ≤ H) :
    1 ≤ H*P.N*Dates.mass B b₀ p*p.initialScale^4 := by
  exact (all_scales y p).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right major P.hN.le) measureReal_nonneg)
    (by positivity))

end
end CoulombR12.InterpolationDetails
