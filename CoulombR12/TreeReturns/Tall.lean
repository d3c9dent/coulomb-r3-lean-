import CoulombR12.TreeReturns.Cases

/-! The high branch before and after paying for both inverse weights. Keep the full dyadic factor and the maximum over the three actual tolerances. -/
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

open MarkDetails (outside)

theorem massive (np : 0 < N) (qp : 0 < Q) (wide : Q*N^(-ξ/32) ≤ outside N b τ) :
    Q^3 * N^(-a-b) ≤ N^(-1-a+4*τ+ξ/16) * Q := by
  have g := pow_le_pow_left₀ (by positivity) wide 2
  rw [mul_pow,outside,←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le] at g
  have m : Q^2 * N^(-a-b) ≤ N^(-1-a+4*τ+ξ/16) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np ((-ξ/32)*((2:ℕ):ℝ)))
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right g (Real.rpow_nonneg np.le _)).trans_eq ?_
    rw [←Real.rpow_add np,←Real.rpow_add np]
    congr 1
    push_cast
    ring
  exact le_trans (le_of_eq (by ring : Q^3*N^(-a-b) = Q^2*N^(-a-b)*Q))
    (mul_le_mul_of_nonneg_right m qp.le)

theorem low_pair (np : 0 < N) (m : effective N Q ≤ N^(a+v/10)) :
    Q^3 * N^(-a-b) ≤ N^(-1-b+v/10) := by
  apply le_of_mul_le_mul_left _ np
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right m (Real.rpow_nonneg np.le _)).trans_eq ?_
  rw [←Real.rpow_add np,show a+v/10+(-a-b) = 1+(-1-b+v/10) by ring,
    Real.rpow_add np, Real.rpow_one]

def highRate (a b j τ : ℝ) := -1-a-b + max (max 0 j) (b+4*τ)
def radiusAt (N Q C j : ℝ) := C*radius N Q * N^(max 0 j/2)

theorem high (nn : 1 ≤ N) (qp : 0 < Q) (qu : Q ≤ 1) (lower : N^a ≤ 2*h) :
    Q/h * (radiusAt N Q C j + outside N b τ)^2 * N^(-b) ≤
      4*(C^2+1)*N^(highRate a b j τ) := by
  have g := MarkDetails.price (v:=2*max 0 j/3) (C:=C) (b:=b) (τ:=τ) nn qp qu lower
  rw [MarkDetails.hit,MarkDetails.budget,show 3*(2*max 0 j/3)/4 = max 0 j/2 by ring,
    show 3*(2*max 0 j/3)/2 = max 0 j by ring] at g
  exact g

theorem high_margin (pp : 0 < ψ) (tiny : τ ≤ ψ/1000/100) (loss : δ ≤ ψ/1000/100)
    (row : Row a b ψ j δ) (hi : ψ/1000/4 ≤ a) (bn : 0 ≤ b) :
    highRate a b j τ + δ < -1 - ψ/1000/8 ∧
    -1-a+4*τ+(ψ/1000)/16 + δ < -1 - ψ/1000/8 := by
  refine ⟨?_,by linarith⟩
  unfold highRate
  rcases max_choice (max 0 j) (b+4*τ) with s|s
  · rw [s]
    rcases max_choice 0 j with v|v
    · linarith
    rw [v]
    rcases row with ⟨k,_,h⟩|⟨k,h⟩|⟨k,_,h⟩
    · rcases max_choice a b with r|r <;> linarith
    · linarith
    linarith
  rw [s]
  linarith

end
end CoulombR12.TreeReturns
