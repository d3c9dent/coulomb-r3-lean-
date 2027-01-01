import CoulombR12.Exceptional.Spread

/-! The three exponents used for concentration in a short time interval,
for uncovered target pieces and for the complement of the lower level. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}

def radius (P : Density T) (R D p : ℝ) := 2*(width P R D * p)

theorem square_power {M α β x : ℝ} (hp : 0 < p) (mn : 0 ≤ M)
    (h : (p*x)^2 ≤ (M*p^α)*p^β) : x ≤ (M+1)*p^((α+β-2)/2) := by
  have e : (M*p^α)*p^β ≤ (p*((M+1)*p^((α+β-2)/2)))^2 := by
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hp.le,← Real.rpow_two p,
      mul_left_comm ((p:ℝ)^(2:ℝ)),←Real.rpow_add hp,
      show (2:ℝ)+(α+β-2)/2*↑(2:ℕ)=α+β by push_cast;ring,Real.rpow_add hp,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  exact le_of_sq_le_sq (h.trans e) (by positivity)

theorem spread_power (h : Trace T D Z) (m : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2) {b e α β : ℝ} (be : b ≤ e)
    (sub : S ⊆ contacts P K l Z d p (Icc b e)) (u : α ≤ 1) (cn : 0 ≤ C)
    (len : e-b ≤ C * p^α) (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^β) :
    (velocities R).real S ≤ (C+3)*p^((α+β-2)/2) := by
  rw [show C+3=C+2+1 by ring]
  apply square_power pp (by positivity)
  refine (spread_square h m hl pp hp be sub).trans (mul_le_mul ?_ low measureReal_nonneg (by positivity))
  have b₁ := Real.rpow_le_rpow_of_exponent_ge pp pu u
  rw [Real.rpow_one] at b₁
  linarith

theorem spread_short (h : Trace T D Z) (m : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2) {b : ℝ}
    (sub : S ⊆ contacts P K l Z d p (Icc (b-p^(0.04:ℝ)) (b+p^(0.04:ℝ))))
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ)) :
    (velocities R).real S ≤ 5*p^(0.01:ℝ) := by
  have nn := Real.rpow_nonneg pp.le (0.04:ℝ)
  have g := spread_power (C:=2) (α:=0.04) h m hl pp pu hp (by linarith) sub
    (by norm_num) (by norm_num) (by linarith) low
  norm_num at g ⊢
  exact g

theorem spread_gap (h : Trace T D Z) (m : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2) {b e : ℝ} (be : b ≤ e)
    (sub : S ⊆ contacts P K l Z d p (Icc b e))
    (len : e-b ≤ C * p^(0.45:ℝ)) (cn : 0 ≤ C)
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ)) :
    (velocities R).real S ≤ (C+3)*p^(0.215:ℝ) := by
  have g := spread_power h m hl pp pu hp be sub (by norm_num) cn len low
  norm_num at g ⊢
  exact g

theorem spread_whole (h : Trace T D Z) (m : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2)
    (sub : S ⊆ contacts P K l Z d p (Icc 0 T))
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(2.01:ℝ)) :
    (velocities R).real S ≤ (T+3)*p^(0.005:ℝ) := by
  have t := hl.1.trans hl.2
  have g := spread_power (α:=0) h m hl pp pu hp t sub (by norm_num) t (by simp) low
  norm_num at g ⊢
  exact g

end Exceptional
end
end CoulombR12
