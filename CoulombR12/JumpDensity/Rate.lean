import CoulombR12.JumpDensity.Hit

/-! The saving δ¹³¹ from uniform radial enlargement by η = δ¹⁵⁰ and the original time mesh. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Rotation (SO haar matrix)
open ScatteringLaw (act average profile axis axis_unit)
variable {r δ η s t C K a N : ℝ} {f : R3 → ℝ≥0∞} {j x : R3}
set_option synthInstance.maxSize 8192

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {T σ R D : ℝ} {P : Density T} {k : Fork.Leg P} {U : Set (R3 × SO)} {Z : ℝ → R3}

lemma scales (np : 0 < N) :
    roughH N = N^(-(1/4:ℝ)) ∧ roughEta N = N^(-(1/20:ℝ)) ∧
    roughDelta N = N^(-(1/3000:ℝ)) ∧ roughEta N = roughDelta N ^ 150 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold roughEta roughDelta
  rw [←Real.rpow_mul_natCast np.le]
  norm_num

theorem power131 (C : ℝ) (dp : 0 < δ) :
    let η := δ^150
    C * (δ^19)⁻¹ * η⁻¹ * η^3 * η⁻¹ = C*δ^131 ∧ C * η / δ^19 = C*δ^131 := by
  dsimp only
  constructor <;> field_simp

set_option maxRecDepth 4096 in
theorem large (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1)
    (rp : 0 < R) (dn : 0 ≤ D) (c : 1 ≤ C) (pu : (growth P+1)*(C*δ^150) ≤ 1)
    (big : δ^6 ≤ ‖j‖) (f : Branch.Speed Z T D) (m : MeasurableSet U)
    (g : ∀ e ∈ U, e.1 ∈ Jump.good k σ R δ)
    (u : ∀ e ∈ U, Jump.phase k σ j e ∈ Jump.visits P Z σ D (C*δ^150)) :
    ((roughPinVelocityLaw R).prod haar) U ≤ ENNReal.ofReal (tariff P R D * C^2 * δ^131) :=
  (enlarged_hit (k:=k) (j:=j) (η:=δ^150) (C:=C) h dp du rp dn (pow_pos dp 150) c pu big f m g u).trans_eq
    (congrArg ENNReal.ofReal (power131 (tariff P R D * C^2) dp).2)

end
end CoulombR12.JumpDensity
