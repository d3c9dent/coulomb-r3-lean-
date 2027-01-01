import CoulombR12.Encounters.Short

/-! Explicit logarithmic coefficient for the secondary peak in the physical encounter tail. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

theorem secondary_tail (F : Profile P i j) {A₀ : ℝ} (hp : 0 < A₀) (hN : 3 ≤ P.N) :
    (A₀ * Real.log P.N)⁻¹ * (F.firstError + F.remote) ≤
      (F.Cq^2 + F.qFactor * (2 + Real.log F.Cq)^2 * F.K₃) / A₀ * Real.log P.N * F.ss / F.Q := by
  have n := F.hss
  have q := F.hQ
  have k := F.pos₃
  have f := F.qFactor_pos
  have p := log_pos_of_three_le hN
  have l := one_le_pow₀ (one_lt_log_of_three_le hN).le (n:=2)
  have a : F.firstError ≤ F.Cq^2 * Real.log P.N^2 * F.ss / F.Q := by
    unfold Profile.firstError
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) l) n) q.le
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (F.logFactor_upper hN) q.le) f.le)
    (mul_nonneg k.le n)
  refine (mul_le_mul_of_nonneg_left (add_le_add a b)
    (by positivity : 0 ≤ (A₀ * Real.log P.N)⁻¹)).trans_eq ?_
  field_simp

/-- The third term in (encounter:tailnew) needs only the first power of log N.
The constant in front of the inverse square is independent of A₀. -/
theorem pulse_tail (F : Profile P i j) {T Tbar A₀ M : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hM : 1 ≤ M) :
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M * F.h < |t - F.tau|} ≤
      (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
        (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) *
          P.totalWeight i j T A₀ +
            (F.Cq^2 + F.qFactor * (2 + Real.log F.Cq)^2 * F.K₃) / A₀ *
              Real.log P.N * F.ss / F.Q := by
  exact (F.weightMeasure_tail hT hTbar hA₀ hN3 hsT hM).trans
    (add_le_add le_rfl (secondary_tail F hA₀ hN3))

end
end CoulombR12.Encounters
