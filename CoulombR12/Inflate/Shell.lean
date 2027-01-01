import CoulombR12.Graph.Law
import CoulombR3.Section2.RoughPinVolume

/-! A Borel sum over speed shells. The innermost ball pays for all speeds below the comparison accuracy. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

def topSpeed (N ζ : ℝ) := N^(-ζ/4)
def tolerance (N : ℝ) := N^(-(1/10:ℝ))
def scale (N ζ : ℝ) (k : ℕ) := topSpeed N ζ / (2:ℝ)^k
def lift (x : ℝ) := ENNReal.ofReal (x^(5/4:ℝ))
def test (C q x t : ℝ) : ℝ≥0∞ := if t ≤ 2*C*q then lift x else 0

def major (N ζ C t : ℝ) :=
  test C (tolerance N) (N^(1/7:ℝ)) t +
    ∑' k : ℕ, test C (scale N ζ k) (2/scale N ζ k) t

lemma tol_pos (hn : 0 < N) : 0 < tolerance N := Real.rpow_pos_of_pos hn _
lemma scale_pos (hn : 0 < N) (ζ : ℝ) (k : ℕ) : 0 < scale N ζ k := by
  unfold scale topSpeed; positivity

lemma test_meas (C q x : ℝ) : Measurable (test C q x) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma major_meas (N ζ C : ℝ) : Measurable (major N ζ C) :=
  (test_meas ..).add (Measurable.tsum fun _ => test_meas ..)

lemma shell (qp : 0 < Q) (h : Q ≤ topSpeed N ζ) :
    ∃ k, Q ≤ scale N ζ k ∧ scale N ζ k < 2*Q := by
  obtain ⟨k,l,g⟩ := exists_nat_pow_near ((one_le_div qp).mpr h) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at g
  exact ⟨k,(le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ qp).mp l),
    (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ qp).mp g).trans_eq (by ring))⟩

lemma test_hit (h : d ≤ 2*C*q) (xp : 0 ≤ x) (u : x ≤ y) :
    lift x ≤ test C q y d := by
  rw [test,ite_eq_left h]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow xp u (by norm_num))

theorem major_hit (hn : 0 < N) (c : 0 ≤ C) (qp : 0 < Q)
    (small : Q ≤ topSpeed N ζ) (xp : 0 ≤ x) (fee : x ≤ Graph.ceiling N Q)
    (close : d ≤ C*(Q+tolerance N)) : lift x ≤ major N ζ C d := by
  unfold major
  rcases le_total Q (tolerance N) with v|v
  · refine le_trans (test_hit ?_ xp (fee.trans (min_le_left ..))) (le_add_of_nonneg_right bot_le)
    exact close.trans (by nlinarith only [mul_le_mul_of_nonneg_left v c])
  obtain ⟨k,l,g⟩ := shell qp small
  apply le_trans _ (le_add_of_nonneg_left bot_le)
  refine le_trans ?_ (le_tsum _ k)
  have r : Q⁻¹ ≤ 2/scale N ζ k := by
    rw [inv_eq_one_div,div_le_div_iff₀ qp (scale_pos hn ζ k)]
    simpa only [one_mul] using g.le
  exact test_hit (close.trans (by nlinarith only [mul_le_mul_of_nonneg_left l c,mul_le_mul_of_nonneg_left v c])) xp (fee.trans ((min_le_right ..).trans r))

end
end CoulombR12.Inflate
