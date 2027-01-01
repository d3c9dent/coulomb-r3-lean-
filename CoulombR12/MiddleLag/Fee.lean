import CoulombR12.MiddleLag.Region

/-! Cancel both powers of the radii before summing the medium lags. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MiddleLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (cost raw raw_m edge active upper keep Borel kept_m)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

def fixed (C : ℝ) := (15/14:ℝ)^3 * unitBallVolumeR3^2 * C^6

lemma fixed_nn (C : ℝ) : 0 ≤ fixed C := by unfold fixed;positivity

def price (C d N : ℝ) := fixed C * ((d⁻¹)^3/(cut N)^2)

lemma price_nn (C : ℝ) (dn : 0 ≤ d) (N : ℝ) : 0 ≤ price C d N :=
  mul_nonneg (fixed_nn C) (by positivity)

lemma cancel (cn : 0 ≤ C) (dp : 0 < d) :
    density i j * (ENNReal.ofReal (((14/15:ℝ)*d)⁻¹ ^ 3) *
      (ENNReal.ofReal (unitBallVolumeR3*(C*i.p)^3) *
        ENNReal.ofReal (unitBallVolumeR3*(C*j.p)^3))) =
      ENNReal.ofReal (fixed C * ((d⁻¹)^3/(i.q*j.q))) := by
  have lp := i.pp
  have rp := j.pp
  have lq := i.qp
  have rq := j.qp
  have w := TwoChords.unitBallVolumeR3_pos
  unfold density fixed
  simp only [←ENNReal.ofReal_mul (by positivity : 0 ≤ (i.p^3*i.q)⁻¹),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ unitBallVolumeR3*(C*i.p)^3),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ ((14/15:ℝ)*d)⁻¹ ^ 3)]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma at_dates (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (fi : fine i) (fj : fine j)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (dp : 0 < d) (lo : d ≤ |t-s|) (hi : |t-s| ≤ Local.localTime F.toDensity.M)
    (x z : PhasePoint) :
    (∫⁻ y, raw F i j x z y s t) ≤ ENNReal.ofReal (price C d n) := by
  refine (cap F i j x z s t).trans ((mul_le_mul_right (measure F i j cn hs ht dp lo hi x z)
    (density i j)).trans ?_)
  rw [cancel i j cn dp]
  have h := (LaunchPrice.positive (zero_lt_one.trans_le n₁)).2.1
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (fixed_nn C)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((sq (cut n)).le.trans (mul_le_mul fi.1 fj.1 h.le i.qp.le))

end
end CoulombR12.MiddleLag
