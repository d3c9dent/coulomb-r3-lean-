import CoulombR12.EarlyDetails.Deflection
import CoulombR12.MarkDetails.Scales

/-! Uniform little-o estimate for the off-pair primitive with variable speed and variable exponent of the largest neighboring weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EarlyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Scattering (halfCore)
open MarkDetails (logFee)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R J ψ Ω ν : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

open Asymptotics

theorem off_pair (small : 2*τ < ψ/2) {v Q : ℕ → ℝ}
    (bounds : ∀ᶠ n in atTop, v n ≤ ψ ∧ 0 < Q n ∧ Q n ≤ 1) :
    (fun n : ℕ => MarkDetails.outside n (v n) τ)
      =o[atTop] fun n : ℕ => radius n (Q n) * (n:ℝ)^ψ := by
  apply isLittleO_iff.mpr
  intro ε ep
  filter_upwards [bounds,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (sub_pos.mpr small)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ε⁻¹] with n b nn k
  have np := zero_lt_one.trans_le nn
  have l := Marks.split (d:=ψ) np b.2.1 b.2.2
  have z := Marks.wide_pos (d:=ψ) np b.2.1
  unfold Marks.wide at z
  rw [Real.norm_of_nonneg (by unfold MarkDetails.outside;positivity),Real.norm_of_nonneg z.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left l ep.le)
  apply (inv_mul_le_iff₀ ep).mp
  apply le_trans (mul_le_mul_of_nonneg_right (show ε⁻¹ ≤ (n:ℝ)^(ψ/2-2*τ) from k)
    (by unfold MarkDetails.outside;positivity))
  unfold MarkDetails.outside Marks.raw
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith [b.1])

end
end CoulombR12.EarlyDetails
