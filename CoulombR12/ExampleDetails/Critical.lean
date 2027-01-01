import CoulombR12.ExampleDetails.Scalar
import CoulombR12.ExampleDetails.Dimension

/-! Equality case of the radial comparison, including simplicity, without appealing to a spectral theorem. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (Nonnegative)
open Exceptional (blockB)
open Isometries (Invariant)

/-- The positive scalar solution is unique up to scale. Its vector
direction realizes the adverse eigenvalue at every interior time. -/
theorem critical_mode (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (vn : v ≠ 0) (k : blockB P a b z v = 0) :
    a = 0 ∧ b = S ∧ Module.finrank ℝ (blockB P a b z).toLinearMap.ker ≤ 1 ∧
    ∃ (e : R3) (φ u : ℝ → ℝ), ‖e‖ = 1 ∧
      Dirichlet (fun t => -kappa P t) φ u a b ∧
      (∀ t ∈ Icc a b, blockB P a t z v = φ t • e) ∧
      (∀ t ∈ Ioo a b, 0 < φ t ∧ P.J t (P.move a t z).1 e = -kappa P t • e) ∧
      ∀ ψ w, Dirichlet (fun t => -kappa P t) ψ w a b →
        ∃ c : ℝ, ∀ t ∈ Icc a b, ψ t = c * φ t := by
  obtain ⟨d,r⟩ := shooting_kernel P h a₀ ab bs st q z
  obtain ⟨a',b'⟩ := r v vn k
  obtain ⟨e,φ,u,one,cp,cu,pa,pb,g,l⟩ := positive_mode P h a₀ ab bs st q z vn k
  have m : Dirichlet (fun t => -kappa P t) φ u a b :=
    ⟨ab,cp,cu,pa,pb,fun t ht => (l t ht).2.1,fun t ht => (l t ht).2.2⟩
  refine ⟨a',b',d,e,φ,u,one,m,g,?_,fun ψ w n => m.simple n (fun t ht => (l t ht).1)⟩
  intro t ht
  have p := (l t ht).1
  refine ⟨p,smul_right_injective R3 p.ne' ?_⟩
  have i := Ioo_subset_Icc_self ht
  have j := eigen P h a₀ ab bs st q z k i
  rw [g _ i,map_smul,smul_comm (-kappa P t)] at j
  exact j

end
end CoulombR12.ExampleDetails
