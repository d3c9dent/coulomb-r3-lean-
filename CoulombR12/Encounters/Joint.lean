import CoulombR12.Encounters.Width

/-! One uniform physical calibration for the two prefixes and the hard comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Passages.Angles Passages.Marks Passages.Mixed
variable {β γ A C Tbar ψ K b₀ : ℝ} {B : VlasovBackground} {d : Calibration B}
  {p : LocalTestParams} {Λ : Finset ℝ}

/-- The same isolation threshold works in the classification, the comparison
with the repulsive Kepler flight, and the transfer between independent prefixes.
It is fixed before either the normalization A or the thresholds in the list. -/
theorem joint (B : VlasovBackground) (β : ℝ) :
    ∃ d : Calibration B, ∀ {Λ : Finset ℝ} {p : LocalTestParams} {ψ γ A C Tbar K b ε C₇ : ℝ},
    Fine p ψ → ψ < 1/1000 → (∀ ν ∈ Λ, 0 < ν) → p.nu ∈ Λ →
    γ < ψ/2 → 0 < A → 0 < Tbar → Tbar ≤ 1 → 0 ≤ C →
    0 ≤ K → b < p.nu → 2*ε < p.nu → 0 ≤ C₇ →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Prefix.{u} d P β γ A C Tbar ψ Λ p →
      Local B P d.tol Tbar A p ∧ ordered d P Tbar A ψ p ∧
      (∀ e : LocalEdge P, P.N^(7/10:ℝ) < weight e B.T Tbar A → prediction d P Tbar C₇ R e) ∧
      ∀ {P' : GroupSystem n}, Prefix.{u} d P' β γ A C Tbar ψ Λ p →
        Transfer d P P' Tbar A ψ K b ε p := by
  obtain ⟨d,h⟩ := Calibration.exists_uniform.{u} B β
  refine ⟨d,?_⟩
  intro Λ p ψ γ A C Tbar K b ε C₇ f z q m g a i t c k u e j
  obtain ⟨R,r,x⟩ := hard_for h f z q m g a i t c j
  refine ⟨R,r,?_⟩
  filter_upwards [x,local_for h f z q m g a i c, transfer_mix h f q m g a i c k u e]
    with n l v w P H
  exact ⟨(v H).1,(v H).2,l H,fun {_} => w H⟩

end
end CoulombR12.Encounters
