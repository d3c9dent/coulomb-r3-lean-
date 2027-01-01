import CoulombR12.AnchorDetails.Physical

/-! Exact passage and baseline radii in encounter:offstrong before replacing the pulse weight by the integrated weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open CoulombR12.Tree (μ₀ μ₁)
open Restoration (R)
open scoped Interval
variable {B : IntervalBackground} {N s t C τ δ χ ν Q M : ℝ} {X : ℝ → Pair} {x : Pair}

open Passages (Profile)
open Passages.Angles (Calibration)
open Coordinates PinMoment
open AnchorFlight
variable {n : ℕ} {P : GroupSystem n} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right} {μ ψ A Z : ℝ}

theorem scales (np : 0 < N) (χ : ℝ) :
    R χ N = R 0 N * N^χ ∧ R 0 N = (Real.sqrt N)⁻¹ := by
  unfold R
  rw [add_zero,Real.rpow_add np,Real.rpow_neg np.le,←Real.sqrt_eq_rpow]
  exact ⟨rfl,rfl⟩

theorem radius (F : Profile P e.left e.right) (δ : ℝ) :
    Passages.radius P.N F.Q * Real.sqrt (F.Dscale/P.N^δ) =
      R 0 P.N * Real.sqrt (F.Wscale/P.N^δ) := by
  have q := Real.sqrt_pos.mpr F.hQ
  rw [Passages.radius,(scales P.hN 0).2,F.Dscale_eq,mul_div_assoc,
    Real.sqrt_mul F.hQ.le]
  field_simp

lemma square (F : Profile P e.left e.right) (δ : ℝ) :
    P.N * (R 0 P.N * Real.sqrt (F.Wscale/P.N^δ))^2 * P.N^δ = F.Wscale := by
  have p := P.hN
  have w := F.Wscale_pos
  rw [(scales p 0).2,mul_pow,inv_pow,Real.sq_sqrt p.le,Real.sq_sqrt (by positivity)]
  field_simp

theorem off (h : Peak cal e F M δ s) (dn : 0 ≤ δ) (nn : 1 ≤ P.N)
    (ht : t ∈ Icc 0 P.t₁) (far : F.Dscale ≤ 1 ∨ F.lag ≤ |t-F.tau|) :
    Passages.radius P.N F.Q * Real.sqrt (F.Dscale/P.N^δ) ≤ P.r e.left e.right t := by
  rw [radius]
  have y := h.distant dn nn ht far
  rw [←square F δ] at y
  exact le_of_sq_le_sq (le_of_mul_le_mul_left
    (le_of_mul_le_mul_right y (Real.rpow_pos_of_pos P.hN _)) P.hN) (F.hsep _ ht).le

end
end CoulombR12.AnchorDetails
