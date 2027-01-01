import CoulombR12.OneKernel.Potential
import CoulombR3.Section3.KickAccuracy
import CoulombR3.Section3.VolumeRate

/-! A pointwise witness may depend on the time. At a negative time the radius is measured at zero and the shear leaves velocity unchanged. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

open CoulombR3.Section3

/-- The physical bin is read before shearing. The budget p may be enlarged by a bridge cube. -/
def Admits (N μ p q t : ℝ) (V : R3) : Prop :=
  ∃ z : PhasePoint, N^(-1/2-μ) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ p ∧ q ≤ 2*TreeVolume.scale N z ∧
      ‖(Restoration.castPin t z).2-V‖ ≤ q/8

lemma speed {t : ℝ} {V : R3} (m : Admits N μ p q t V)
    (pot : ∀ r q : ℝ, N^(-1/2-μ) ≤ r → N^(-32*μ) ≤ q → (Real.sqrt (N*r))⁻¹ ≤ (1/8)*q)
    (s : N^(-32*μ) ≤ q) (small : p < q/8) :
    q/8 ≤ ‖V‖ := by
  obtain ⟨z,l,u,qz,v⟩ := m
  change ‖z.2 - V‖ ≤ q/8 at v
  have w := (norm_sub_norm_le z.2 V).trans v
  have h := qz.trans (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ)
    (‖z.1‖+‖z.2‖+(Real.sqrt (N*‖z.1‖))⁻¹)) (by norm_num))
  linarith [pot _ _ l s]

lemma admitted {n : ℕ} (P : GroupSystem n) (i j : Fin n) (t : ℝ) (V : R3)
    (l : P.N^(-1/2-μ) ≤ P.r i j (max t 0))
    (u : P.r i j (max t 0) ≤ p)
    (m : q ≤ 2*P.qScale i j (max t 0))
    (v : ‖(TreeVolume.actual P i t).2-(TreeVolume.actual P j t).2 - V‖ ≤ q/8) :
    Admits P.N μ p q t V :=
  ⟨(P.x i (max t 0)-P.x j (max t 0),P.vRel i j (max t 0)),l,u,m,v⟩

end
end CoulombR12.OneKernel
