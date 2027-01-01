import CoulombR12.TreeReturns.Low

/-! All three improvements use one spare factor. Above the split the entire mass is enough. Below it retain Q only on the first term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}

def Saving (N Q S v : ℝ) :=
  S ≤ N^(-v/4) ∨ Q ≤ N^(-v/10) ∨ ∃ q : ℝ, 0 ≤ q ∧ q ≤ N^(-v/10) ∧ S ≤ q^2

variable {S : ℝ} (nn : 1 ≤ N) (qp : 0 < Q) (qu : Q ≤ 1) (vp : 0 < v)
    (sn : 0 ≤ S) (su : S ≤ 1) (saving : Saving N Q S v)

include nn qp qu vp su saving in
theorem saved : S*Q ≤ N^(-v/10) := by
  rcases saving with third|low|⟨q,l,h,m⟩
  · refine (mul_le_mul_of_nonneg_right third qp.le).trans ?_
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans nn) _) qu).trans
      (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
  · exact (mul_le_of_le_one_left qp.le su).trans low
  have q1 := h.trans (Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith))
  exact (mul_le_mul_of_nonneg_right m qp.le).trans
    ((mul_le_of_le_one_right (sq_nonneg q) qu).trans ((sq_le l q1).trans h))

include nn qp qu vp sn su saving in
theorem mass_only (a₀ : -v/20-δ ≤ a) (heavy : 1-v/40 ≤ b) :
    S * (Q^3 * N^(-a-b)) ≤ N^(-1-v/40+δ) := by
  have u := saved nn qp qu vp su saving
  have x : S*Q^3 ≤ N^(-v/10) :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one qp.le qu (by decide : 3 ≠ 0)) sn).trans u
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right x (Real.rpow_nonneg (zero_le_one.trans nn) _)).trans ?_
  rw [←Real.rpow_add (zero_lt_one.trans_le nn)]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

include nn qp qu vp sn su saving in
theorem improved (a₀ : -v/20-δ ≤ a) (b₀ : v-δ ≤ b)
    (tp : 0 ≤ τ) (loss : δ ≤ v/10) :
    S * (Q * N^(-a-b) * lowP N Q b v τ ^ 2) ≤
      4*N^(-1-v/20+4*τ+δ) := by
  have np := zero_lt_one.trans_le nn
  have u := saved nn qp qu vp su saving
  have l : N^(-1-a) * (S*Q) * N^(4*τ) ≤ N^(-1-v/20+4*τ+δ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by positivity :
      0 ≤ N^(-1-a))) (by positivity : 0 ≤ N^(4*τ))).trans ?_
    rw [←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  have g : S*(N^(-1-a)*N^(-b+v/20)) ≤ N^(-1-v/20+4*τ+δ) := by
    refine (mul_le_of_le_one_left (by positivity) su).trans ?_
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  refine (mul_le_mul_of_nonneg_left (low (v:=v) np qp) sn).trans ?_
  linarith only [g,l]

end
end CoulombR12.TreeReturns
