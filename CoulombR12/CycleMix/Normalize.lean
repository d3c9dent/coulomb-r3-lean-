import CoulombR12.CycleMix.Constants

/-! Uniform normalization of the main-interval width estimate. -/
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

lemma normalize (h : 1 ≤ H) (p : 0 < L) (q : 0 < R)
    (a : L ≤ H) (b : L/R ≤ H) (c : C ≤ H) :
    C*Real.sqrt (L/R)*Real.sqrt (U*(L*V)) ≤ H^2*Real.sqrt (U*V) := by
  have e : Real.sqrt (L/R)*Real.sqrt L ≤ H := by
    rw [←Real.sqrt_mul (by positivity),Real.sqrt_le_iff,sq]
    exact ⟨zero_le_one.trans h,mul_le_mul b a p.le (zero_le_one.trans h)⟩
  rw [mul_left_comm U L,Real.sqrt_mul p.le,← mul_assoc, mul_assoc C, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul c e (by positivity) (zero_le_one.trans h)) (Real.sqrt_nonneg _)

theorem factor (c : Prices D w b₀ N) (h : 1 ≤ N)
    {i j : Fin n} (F : Profile P i j) (r : F.c = D.c) (t : F.stop = B.T)
    (theta : pulseTheta N F.p F.Q ≤ D.theta) :
    2 * (bulkTraceConst B w.β + 1) / F.c *
      (1 + 2 * Real.log (1 + F.Q * P.t₁ / F.p) / F.c) ≤ cost N := by
  have s : P.t₁ ≤ 1 := (F.law.st.trans_eq t).trans B.hT_le_one
  rw [r]
  refine le_trans ?_ c.main
  apply mul_le_mul_of_nonneg_left _ (by positivity [bulkTraceConst_pos B w.β,D.cp])
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (width_log h F.p_pos F.hQ F.hQ1 F.law.time s theta) (by norm_num)) D.cp.le)


end
end CoulombR12.CycleMix
