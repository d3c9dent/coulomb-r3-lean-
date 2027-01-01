import CoulombR12.AnglePayment.Weight

/-! Replace the inverse weight before integration. The factor Q squared cancels exactly and the logarithm in W* increases the third log power to the fourth. -/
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

def fee (cal : Calibration B) (A : Graph.Settings) (n : ℕ) (Q δ : ℝ) :=
  ENNReal.ofReal ((n:ℝ)^δ / reserve cal A n Q)

theorem before (r : Dates.Ready cal A w.p Λ d Y P) (wide : 2*w.p.lam ≤ μ₀)
    (big : P.N^μ₀ ≤ bulkWeight P B.T A.A e.left e.right)
    (nn : 3 ≤ (n:ℝ)) (qp : 0 < Q) (bin : Q/2 ≤ e.initialScale)
    (large : P.N^(-2*ι₀) ≤ angle e) (δ : ℝ) :
    ENNReal.ofReal ((n:ℝ)^δ / Dates.mass B A e) ≤ fee cal A n Q δ :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (positive cal A nn qp) (actual r wide big nn qp bin large))

theorem cancel (cal : Calibration B) (A : Graph.Settings) (nn : 3 ≤ (n:ℝ)) (qp : 0 < Q)
    (δ : ℝ) :
    (n:ℝ)^δ / reserve cal A n Q * Q^2 * (n:ℝ)^(-Fan.η/1000) =
      (price cal A)⁻¹ * Real.log n * (n:ℝ)^(-1+δ+4*ι₀-Fan.η/1000) := by
  have o : 1 < (n:ℝ) := by linarith
  have np := zero_lt_one.trans o
  have lp := Real.log_pos o
  have cp := price_pos cal A
  have i : (n:ℝ)^(-1+δ+4*ι₀-Fan.η/1000) =
      (n:ℝ)^δ / (n:ℝ)^(1-4*ι₀) * (n:ℝ)^(-Fan.η/1000) := by
    rw [←Real.rpow_sub np,←Real.rpow_add np]
    ring_nf
  rw [i,reserve]
  field_simp

def bound (cal : Calibration B) (A : Graph.Settings) (K : ℝ≥0∞) (n : ℕ) (δ : ℝ) :=
  K * ENNReal.ofReal ((price cal A)⁻¹) * ENNReal.ofReal (Real.log n ^ 4) *
    power n (-1+δ+4*ι₀-Fan.η/1000)

theorem cost (cal : Calibration B) (A : Graph.Settings) (nn : 3 ≤ (n:ℝ)) (qp : 0 < Q)
    (δ : ℝ) (K : ℝ≥0∞) :
    fee cal A n Q δ *
      (K * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal (Q^2) * power n (-Fan.η/1000)) =
        bound cal A K n δ := by
  have z := Real.log_pos (by linarith : 1 < (n:ℝ))
  have c := price_pos cal A
  have l := positive cal A nn qp
  unfold bound fee power
  rw [show Real.log n ^ 4 = Real.log n * Real.log n ^ 3 by ring,
    ENNReal.ofReal_mul z.le]
  have j := congrArg ENNReal.ofReal (cancel cal A nn qp δ)
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^δ / reserve cal A n Q * Q^2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^δ / reserve cal A n Q),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (price cal A)⁻¹ * Real.log n),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (price cal A)⁻¹)] at j
  calc
    _ = K * ENNReal.ofReal (Real.log n^3) *
        (ENNReal.ofReal ((n:ℝ)^δ / reserve cal A n Q) * ENNReal.ofReal (Q^2) *
          ENNReal.ofReal ((n:ℝ)^(-Fan.η/1000))) := by ac_rfl
    _ = _ := by rw [j];ac_rfl

end
end CoulombR12.AnglePayment
