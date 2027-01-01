import CoulombR12.LaunchPrice.Powers
import CoulombR12.FreeDwell.Crude

/-! All slow and broad bins and the first or last time strip, without any assumption about an interior interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N M C K b p q r u v s t θ η μ δ α τ ι ψ L A S D E ε : ℝ}

/-- A single description of a dyadic bin at the printed lower product scale. -/
structure Bin (N C : ℝ) where
  p : ℝ
  q : ℝ
  pp : 0 < p
  qp : 0 < q
  top : q ≤ 1
  up : p ≤ C*q
  prod : base N ≤ p*q

variable (i j : Bin N C)

def small (i : Bin N C) := i.q ≤ cut N
def broad (i : Bin N C) := scale N ≤ i.p
def fine (i : Bin N C) := cut N ≤ i.q ∧ i.p ≤ scale N

lemma slow (n₁ : 1 ≤ N) (sm : small j) (order : j.q ≤ i.q) :
    (j.p⁻¹)^2*j.q/i.q ≤ pay N := by
  have pos := positive (zero_lt_one.trans_le n₁)
  have b := FreeDwell.product pos.1 i.qp j.pp j.qp j.prod
  have l : j.q^2 ≤ cut N :=
    (show j.q^2 ≤ j.q by rw [sq];exact mul_le_of_le_one_right j.qp.le j.top).trans sm
  refine b.trans ?_
  rw [div_le_iff₀ i.qp,pay,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((show j.q^3 = j.q^2*j.q by ring).le.trans (mul_le_mul l order j.qp.le pos.2.1.le))
    (sq_nonneg _)

lemma large (n₁ : 1 ≤ N) (hi : broad j) (fast : cut N ≤ i.q) :
    (j.p⁻¹)^2*j.q/i.q ≤ pay N := by
  have np := zero_lt_one.trans_le n₁
  have z := positive np
  calc
    _ ≤ ((scale N)⁻¹)^2*1/cut N := by
      have h₁ := z.2.1
      have h₂ := z.2.2.1
      have j₁ := j.qp
      have j₂ := j.pp
      have j₃ := j.top
      unfold broad at hi
      gcongr
    _ ≤ pay N := by
      rw [mul_one,scale,cut,←Real.rpow_neg np.le,←Real.rpow_mul_natCast np.le,
        ←Real.rpow_sub np]
      apply power_le n₁
      norm_num [μ₀,Tree.d₀,Fan.η,ud]

lemma scale_pair (n₁ : 1 ≤ N) :
    scale N ≤ gap N ∧ gap N ≤ split N ∧ split N ≤ 1 ∧ (cut N)^2 ≤ 1 := by
  unfold scale gap split
  refine ⟨Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num),
    Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num),
    Real.rpow_le_one_of_one_le_of_nonpos n₁ (by norm_num),?_⟩
  exact pow_le_one₀ (positive (zero_lt_one.trans_le n₁)).2.1.le (one n₁)

lemma strip (n₁ : 1 ≤ N) (fast : cut N ≤ i.q) :
    (j.p⁻¹)^2*j.q/i.q * (cut N)^2 ≤ pay N := by
  have pos := positive (zero_lt_one.trans_le n₁)
  have b := FreeDwell.product pos.1 i.qp j.pp j.qp j.prod
  refine (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ i.qp,pay,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ j.qp.le j.top)).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_left fast pos.2.1.le)

lemma negative (n₁ : 1 ≤ N) (ff : fine i) :
    i.p/i.q ≤ (cut N)^2 := by
  have np := zero_lt_one.trans_le n₁
  have z := (positive np).2.1
  refine (div_le_div₀ (positive np).2.2.1.le ff.2 z ff.1).trans ?_
  rw [scale,cut,←Real.rpow_sub np,←Real.rpow_mul_natCast np.le]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num [ud])

end
end CoulombR12.LaunchPrice
