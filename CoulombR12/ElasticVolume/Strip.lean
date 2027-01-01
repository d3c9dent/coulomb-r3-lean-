import CoulombR12.ElasticVolume.Motion

/-! At dates within one core width of launch, the short integration interval suffices by itself. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Background
open TreeVolume (pre)
open KeplerVolume (Sample before before_vol left right shift drift return_vol shift_vol group group_vol
  unshear state tendsto_run transfer clock)
open Returns (Seed Threshold Weights)
open DatedPin (Pin)
variable {a T s t N p r d R q τ h α M : ℝ} {n : ℕ}
    {F : FlowData a T} {D : ℝ → ℝ} {Y : Set Sample} {U : Set Seed} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
attribute [local irreducible] Density.move KeplerVolume.run

open Passages (radius radius_sq)
open Passages.Marks (wide)
variable {ρ : ℝ}

lemma strip (nn : 1 ≤ N) (qp : 0 < q) (qu : q ≤ 1) (r : 1/4 ≤ ρ) :
    radius N q / q * q^2 ≤ wide N ρ q ^ 2 := by
  have np := zero_lt_one.trans_le nn
  have sq := Initial.wide_sq np qp ρ
  rw [sq, le_div_iff₀ qp]
  apply le_of_sq_le_sq _ (Real.rpow_pos_of_pos np _).le
  rw [mul_pow,mul_pow, div_pow, radius_sq np qp,←Real.rpow_mul_natCast np.le]
  have z : q^3 ≤ 1 := pow_le_one₀ qp.le qu
  calc
    _ = N⁻¹*q^3 := by field_simp
    _ ≤ N⁻¹ := mul_le_of_le_one_right (by positivity) z
    _ ≤ _ := by
      rw [←Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le nn
      push_cast;linarith

end
end CoulombR12.ElasticVolume
