import CoulombR12.MeasuredChord.Payment
import CoulombR12.TwoWeights.Seed

/-! A deterministic W* at the fixed speed bin, valid on every compatible history and before constructing any majorant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnglePayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open FirstEquality (power power_plus power_le)
open TreeVolume (Config)
variable {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {B : VlasovBackground}
  {cal : Calibration B} {e : LocalEdge P} {N Y Q C δ G d τ ξ : ℝ}
  {w : Coordinates.Range} {Λ : Finset ℝ} {I : Type} [Fintype I]

def price (cal : Calibration B) (A : Graph.Settings) := cal.lower / (4*A.A)

def reserve (cal : Calibration B) (A : Graph.Settings) (N Q : ℝ) :=
  price cal A * N^(1-4*ι₀) * Q^2 / Real.log N

lemma price_pos (cal : Calibration B) (A : Graph.Settings) : 0 < price cal A :=
  div_pos cal.lp (by positivity [A.ap])

lemma positive (cal : Calibration B) (A : Graph.Settings) (nn : 3 ≤ N) (qp : 0 < Q) :
    0 < reserve cal A N Q := by
  have j : 1 < N := by linarith
  have l := Real.log_pos j
  have p := zero_lt_one.trans j
  unfold reserve
  positivity [price_pos cal A]

theorem identity (cal : Calibration B) (A : Graph.Settings) (np : 0 < N) (Q : ℝ) :
    reserve cal A N Q = (A.A * Real.log N)⁻¹ * cal.lower *
      (N * (Q/2)^2 * (N^(-2*ι₀))^2) := by
  unfold reserve price
  rw [←Real.rpow_mul_natCast np.le,show (-2*ι₀)*((2:ℕ):ℝ) = -(4*ι₀) by norm_num;ring,
    sub_eq_add_neg,Real.rpow_add np,Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem lower (app : cal.Applies e) (A : Graph.Settings) (nn : 3 ≤ P.N)
    (qp : 0 < Q) (bin : Q/2 ≤ e.initialScale) (large : P.N^(-2*ι₀) ≤ angle e) :
    reserve cal A P.N Q ≤ Dates.mass B A e := by
  have z := Real.log_pos (by linarith : 1 < P.N)
  have np := P.hN
  rw [identity cal A np]
  refine le_trans ?_ (cal.lower_bound A.ap A.tp nn e app)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bin 2) np.le)
      (pow_le_pow_left₀ (by positivity) large 2) (by positivity) (by positivity))
      (by positivity [cal.lp,A.ap])

theorem actual (r : Dates.Ready cal A w.p Λ d Y P) (wide : 2*w.p.lam ≤ μ₀)
    (big : P.N^μ₀ ≤ bulkWeight P B.T A.A e.left e.right)
    (nn : 3 ≤ (n:ℝ)) (qp : 0 < Q) (bin : Q/2 ≤ e.initialScale)
    (large : P.N^(-2*ι₀) ≤ angle e) :
    reserve cal A n Q ≤ Dates.mass B A e := by
  have iso := r.actual.large e ((Real.rpow_le_rpow_of_exponent_le r.jump.one wide).trans
    (big.trans_eq (Graph.weight_eq r.setup r.stop A e).symm))
  rw [←r.size]
  exact lower (r.cert e iso) A (r.size.symm ▸ nn) qp bin large

end
end CoulombR12.AnglePayment
