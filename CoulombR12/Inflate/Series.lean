import CoulombR12.Inflate.Shell

/-! Exact exponents for the inner ball and geometric series of outer shells. -/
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

def decay := ((2:ℝ)⁻¹)^(3/4:ℝ)
def gain (N ζ : ℝ) := 2^(5/4:ℝ) * N^(-(3*ζ/16))

lemma inside (hp : 0 < N) :
    (N^(1/7:ℝ))^(5/4:ℝ) * tolerance N ^ 2 = N^(-(3/140:ℝ)) := by
  rw [tolerance,←Real.rpow_mul hp.le,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  norm_num

lemma outside (qp : 0 < q) :
    (2/q)^(5/4:ℝ) * q^2 = 2^(5/4:ℝ) * q^(3/4:ℝ) := by
  rw [Real.div_rpow (by norm_num) qp.le,div_mul_eq_mul_div,mul_div_assoc,
    ←Real.rpow_natCast q 2,←Real.rpow_sub qp]
  norm_num

lemma series (hp : 0 < N) (ζ : ℝ) (k : ℕ) :
    (2/scale N ζ k)^(5/4:ℝ) * scale N ζ k ^ 2 = gain N ζ * decay^k := by
  have p : 0 < topSpeed N ζ := by unfold topSpeed; positivity
  rw [outside (scale_pos hp ζ k),scale,div_eq_mul_inv (topSpeed N ζ),←inv_pow,
    Real.mul_rpow p.le (by positivity),←Real.rpow_natCast_mul (by positivity),
    topSpeed,←Real.rpow_mul hp.le,mul_comm (k:ℝ),Real.rpow_mul_natCast (by positivity)]
  unfold gain decay
  rw [show -ζ/4*(3/4)= -(3*ζ/16) by ring,mul_assoc]

lemma decays : 0 ≤ decay ∧ decay < 1 := by
  unfold decay
  exact ⟨by positivity,Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

lemma sum_fees (p : 0 < N) (ζ : ℝ) (a : 0 ≤ A) :
    (∑' k : ℕ, ENNReal.ofReal (A*((2/scale N ζ k)^(5/4:ℝ)*scale N ζ k ^ 2))) =
      ENNReal.ofReal (A*gain N ζ*(1-decay)⁻¹) := by
  have b := (summable_geometric_of_lt_one decays.1 decays.2).mul_left (A*gain N ζ)
  simp only [series p ζ,←mul_assoc]
  rw [←ENNReal.ofReal_tsum_of_nonneg _ b,tsum_mul_left,tsum_geometric_of_lt_one decays.1 decays.2]
  intro k
  have g : 0 ≤ gain N ζ := by unfold gain; positivity
  exact mul_nonneg (mul_nonneg a g) (pow_nonneg decays.1 _)

end
end CoulombR12.Inflate
