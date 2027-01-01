import CoulombR12.EarlyDetails.Deflection
import CoulombR12.JumpPin.Uniform

/-! Time-integrated measure of corrected flights at tolerance R_Q N^ψ with the two inverse weights restored. -/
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

open Returns
open MarkPins (enlarged)
open DatedPin (Pin factor)
variable {W₀ : Weights} {μ₀ : Measure PhasePoint} {A' B : ℝ}

theorem corrected (h : returnCondition W₀ F.toDensity) (S : Threshold W₀ μ₀)
    (D : ℝ) (cl : 1 ≤ C) (ap : 0 ≤ A') (mp : 0 ≤ M)
    (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint), IsCompact K → K ⊆ closedBall 0 D →
      Buffered S c n K → ∀ (J : Set PhasePoint) (Q β b ψ : ℝ), 0 < Q →
      let p := radius n Q * (n:ℝ)^ψ
      enlarged J (factor F C M*p) ⊆ K → (n:ℝ)^(-B) ≤ p →
      ∀ Y : Set Pin, (∀ x ∈ Y, JumpPin.Launch F J p Q C M A' x) →
      ENNReal.ofReal ((n:ℝ)^(-β-b)) * volume Y ≤
        ENNReal.ofReal ((n:ℝ)^(-1-β-b+2*ψ+η:ℝ)) := by
  filter_upwards [JumpPin.volume_bound h S D cl ap mp he hB hc,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 0] with n cost np
  intro K compact inside buf J Q β b ψ qp p dist lo Y spec
  have u := cost K compact inside buf J p Q dist lo qp Y spec
  apply le_trans (mul_le_mul_right u _)
  rw [←ENNReal.ofReal_mul (by positivity),Real.rpow_add np (-1-β-b+2*ψ) η,←identity np qp]
  unfold p
  rw [mul_pow,←Real.rpow_mul_natCast np.le,show ψ*(↑(2:ℕ):ℝ) = 2*ψ by push_cast;ring]
  exact le_of_eq (by congr 1;ring)

end
end CoulombR12.EarlyDetails
