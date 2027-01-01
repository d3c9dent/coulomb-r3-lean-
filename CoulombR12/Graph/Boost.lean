import CoulombR12.Marks.Isolation
import CoulombR12.Marks.Occurrence

/-! Scalar part of (encounter:boost). The truncation acts only on
the increment, so the original physical weight is always retained. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}

def lamp (x z : ℝ) := max 0 (min 1 (2*x/z - 1))
def ceiling (N Q : ℝ) := min (N^(1/7:ℝ)) Q⁻¹
def factor (N Q ζ z x : ℝ) :=
  if Q ≤ N^(-ζ/4) then 1 + lamp x z * (ceiling N Q-1) else 1
def toll (N Q κ a : ℝ) := if Q ≤ N^(-κ) then κ else 10*a
def boost (N ξ m W : ℝ) := max W (min (N^(-ξ)) (m*W))

theorem lamp_bounds (x z : ℝ) : lamp x z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem lamp_start (p : 0 < z) (h : x ≤ z/2) : lamp x z = 0 := by
  exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr
    ((div_le_iff₀ p).mpr (by linarith))))

theorem lamp_end (p : 0 < z) (h : z ≤ x) : lamp x z = 1 := by
  unfold lamp
  rw [min_eq_left (show 1 ≤ 2*x/z-1 by
    have a : 2 ≤ 2*x/z := (le_div_iff₀ p).mpr (by linarith)
    linarith), max_eq_right zero_le_one]

theorem ceiling_lb (n : 1 ≤ N) (q : 0 < Q) (u : Q ≤ 1) :
    1 ≤ ceiling N Q :=
  le_min (Real.one_le_rpow n (by norm_num)) (one_le_inv₀ q |>.mpr u)

theorem factor_bounds (ζ z x : ℝ) (n : 1 ≤ N) (q : 0 < Q) (u : Q ≤ 1) :
    factor N Q ζ z x ∈ Icc (1:ℝ) (ceiling N Q) := by
  have h := ceiling_lb n q u
  unfold factor
  split
  · have g := lamp_bounds x z
    have d := sub_nonneg.mpr h
    exact ⟨le_add_of_nonneg_right (mul_nonneg g.1 d), by
      linarith [mul_le_of_le_one_left d g.2]⟩
  · exact ⟨le_rfl,h⟩

theorem factor_one (p : 0 < z) (h : x ≤ z/2) :
    factor N Q ζ z x = 1 := by simp [factor,lamp_start p h]

theorem factor_full (p : 0 < z) (h : z ≤ x) (r : Q ≤ N^(-ζ/4)) :
    factor N Q ζ z x = ceiling N Q := by simp [factor,r,lamp_end p h]

theorem factor_mono (n : 1 ≤ N) (q : 0 < Q) (u : Q ≤ 1) (p : 0 < z) :
    Monotone (factor N Q ζ z) := by
  intro x y h
  unfold factor
  split
  · exact add_le_add_right (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (min_le_min le_rfl (sub_le_sub
        (div_le_div_of_nonneg_right (by linarith) p.le) le_rfl)))
      (sub_nonneg.mpr (ceiling_lb n q u))) _
  · exact le_rfl

theorem factor_cont (N Q ζ z : ℝ) : Continuous (factor N Q ζ z) := by
  by_cases h : Q ≤ N^(-ζ/4)
  · unfold factor
    simp only [h,ite_true]
    unfold lamp
    simp only [div_eq_mul_inv]
    fun_prop
  · unfold factor
    simp only [h,ite_false]
    exact continuous_const

theorem retain (N ξ m W : ℝ) : W ≤ boost N ξ m W := le_max_left ..

theorem boost_one (N ξ W : ℝ) : boost N ξ 1 W = W := by
  rw [boost,one_mul,max_eq_left (min_le_right ..)]

theorem boost_le (h : 1 ≤ m) (p : 0 ≤ W) : boost N ξ m W ≤ m * W :=
  max_le (le_mul_of_one_le_left p h) (min_le_right ..)

theorem boosted (h : W < boost N ξ m W) :
    boost N ξ m W ≤ N^(-ξ) ∧ boost N ξ m W ≤ m * W := by
  have p := (lt_max_iff.mp h).resolve_left (lt_irrefl W)
  rw [boost,max_eq_right p.le]
  exact ⟨min_le_left ..,min_le_right ..⟩

theorem no_cycle (n : 1 < N) (small : 4*α < ξ) (h : N^(-(4*α)) ≤ boost N ξ m W) :
    boost N ξ m W = W := by
  refine le_antisymm (le_of_not_gt fun y => ?_) (retain ..)
  exact (Real.rpow_lt_rpow_of_exponent_lt n (neg_lt_neg small)).not_ge (h.trans (boosted y).1)

end Passages.Graph
end
end CoulombR12
