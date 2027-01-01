import CoulombR12.SpanPrices.Scale
import CoulombR12.CycleBins.Rates

/-! The large-span charge for an ordinary comparison with enlarged speed. The gain is confined to the persistent term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SpanPrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open UnmarkedTable (fixedP)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud)
variable {N M C K Q p q x y b μ δ α τ ι ψ L w H A S D E κ : ℝ}

open CycleBins (openFee heldFee)

/-- The two original normalized chord charges. Only the second carries
a squared enlarged speed. The first can be estimated without a velocity gain. -/
theorem chb (np : 0 < N) :
    openFee N 1 1 (N^(-4*α)) q (price N M τ) +
      heldFee 1 q (price N M τ) =
    N^(-1+4*α)*((q+price N M τ)/q) + (price N M τ*(q+price N M τ))^2 := by
  rw [openFee,heldFee,one_mul,one_mul,one_mul,neg_mul,Real.rpow_neg np.le,inv_inv,
    Real.rpow_add np,Real.rpow_neg_one,mul_comm (N^(4*α))]

def common (N δ α τ : ℝ) := N^(-1+δ+4*α+2*τ)

lemma direct (n₁ : 1 ≤ N) (tn : 0 ≤ τ) (low : N^(-(1/3:ℝ)) ≤ q) :
    N^(-M+δ)*(N^(-1+4*α)*((q+price N M τ)/q)) ≤
      common N δ α τ * (N^(-M) + N^(-(1/6:ℝ)-M/2)) := by
  have np := zero_lt_one.trans_le n₁
  have qp := (Real.rpow_pos_of_pos np _).trans_le low
  have s : (q+price N M τ)/q ≤ 1+N^(-(1/6:ℝ)+M/2+τ) := by
    rw [add_div,div_self qp.ne']
    refine add_le_add le_rfl ((div_le_iff₀ qp).mpr ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low
      (show 0 ≤ N^(-(1/6:ℝ)+M/2+τ) by positivity))
    rw [price,Marks.raw,←Real.rpow_add np]
    congr 1
    ring
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left s (by positivity :
    0 ≤ N^(-M+δ)*N^(-1+4*α))).trans ?_
  rw [mul_add,mul_one,mul_add,common]
  simp only [←Real.rpow_add np]
  apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le n₁ <;> linarith

lemma persistent (n₁ : 1 ≤ N) (an : 0 ≤ α) :
    N^(-M+δ)*price N M τ ^ 2 ≤ common N δ α τ := by
  have np := zero_lt_one.trans_le n₁
  rw [price,Marks.raw,common,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by push_cast;linarith)

lemma prune (n₁ : 1 ≤ N) (qp : 0 ≤ Q) (sm : Q ≤ 1)
    (xq : q+price N M τ ≤ C) (q0 : 0 ≤ q) :
    (q+price N M τ)^2*Q^2 ≤ C^2 * Real.sqrt Q := by
  have p := positive (zero_lt_one.trans_le n₁) M τ
  have h : Q^2 ≤ Real.sqrt Q := by
    have l : Q^2 ≤ Q := by rw [sq];exact mul_le_of_le_one_right qp sm
    exact l.trans (Real.le_sqrt_of_sq_le l)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) xq _) h (by positivity) (by positivity)

lemma gain (np : 0 < N) (sm : Q ≤ N^(-32*μ)) : Real.sqrt Q ≤ N^(-16*μ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,sm.trans_eq ?_⟩
  rw [←Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

end
end CoulombR12.SpanPrices
