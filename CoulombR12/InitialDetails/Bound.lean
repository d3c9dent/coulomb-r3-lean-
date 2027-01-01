import CoulombR12.InitialDetails.Shape

/-! A fixed shape at arbitrary exponent x, followed by the three exponents used at time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

lemma algebra (hn : 0 < N) (hc : 0 ≤ C) (p x : ℝ) (j : ℕ) :
    ENNReal.ofReal N ^ (j+1) * ENNReal.ofReal (C * N^(-p*(1+x))) ^ j =
      ENNReal.ofReal (C^j*N^(1+j-p*j*(1+x))) := by
  rw [← ENNReal.ofReal_pow hn.le,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_pow,← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_natCast, mul_left_comm,← Real.rpow_add hn]
  congr 3
  push_cast
  ring

theorem tree (F : ExtendedBackground) (hn : 3 ≤ (n:ℝ)) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : ℝ) (tr : D.IsTree) (edges : D.edgeFinset.card = j) :
    iid F (Fin n) (occurs F n A x D) ≤
      ENNReal.ofReal (fee F A p ^ j * (n:ℝ)^(1+j-p*j*(1+x))) := by
  have c : Fintype.card V = j+1 := by
    rw [←edges]
    exact tr.card_edgeFinset.symm
  refine (labeled F hn ha hp ht x tr).trans (le_of_eq ?_)
  rw [edges,c,←ENNReal.ofReal_natCast]
  exact algebra (by linarith) (fee_nn F ha p) p x j

def order (b : ℝ) := (3-b)/2
def cost (b : ℝ) (j : ℕ) (x : ℝ) := 1+j-order b*j*(1+x)

lemma order_range (hb : 0 < b) (h : b ≤ 1/10) :
    1 < order b ∧ 2*order b < 3 := by
  unfold order
  constructor <;> linarith

lemma negative (hb : 0 < b) (h : b ≤ 1/10) (hs : σ ≤ 1/10) :
    cost b 2 b = -2*b+b^2 ∧ cost b 2 b < 0 ∧
      cost b 1 (1-3*σ) < 0 ∧ cost b 3 (-1/100) < 0 := by
  have t : cost b 2 b = -2*b+b^2 := by unfold cost order; push_cast; ring
  refine ⟨t,t.trans_lt (by nlinarith),?_,?_⟩
  · have e : (14/10:ℝ)*(17/10) ≤ order b * (1+(1-3*σ)) :=
      mul_le_mul (by unfold order; linarith) (by linarith) (by norm_num) (by unfold order; linarith)
    unfold cost
    push_cast
    linarith
  unfold cost order
  push_cast
  linarith

end
end CoulombR12.InitialDetails
