import CoulombR12.LeafDetails.Derivatives

/-! The two leaf inequalities with actual derivatives, a universal constant eight and the intermediate sum of local fields. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LeafDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}

variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}

theorem differential (hk : 0 < k)
    (h : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X)
    (g : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f Y)
    (ap : 0 < a) (x : Icc c d ⊆ X.J) (y : Icc c d ⊆ Y.J)
    (p : a^2*scaleB X.toGroupSystem c d ≤ C)
    (q : a^2*scaleB Y.toGroupSystem c d ≤ C)
    (bs : s ≤ B.T) (ht : t ∈ Ioo c d) (i : Fin k) :
    let W := leafW hk X Y a t
    let B₁ := scaleB X.toGroupSystem c d
    let B₂ := scaleB Y.toGroupSystem c d
    ‖deriv (X.x i - Y.x i) t‖/a ≤ (W + 2*b)/a ∧
    ‖deriv (X.u i - Y.u i) t‖ ≤ 8*a*(B₁+B₂)*W ∧
      8*a*(B₁+B₂)*W ≤ 16*C*W/a := by
  intro W B₁ B₂
  obtain ⟨xx,xu⟩ := derivatives h bs x ht i
  obtain ⟨yx,yu⟩ := derivatives g bs y ht i
  have r := Ioo_subset_Icc_self ht
  have a₁ := x r
  have a₂ := y r
  rw [(xx.sub yx).deriv,(xu.sub yu).deriv]
  refine ⟨speed hk ap a₁ a₂ (h.2.2.2.2.2.2.2.2 i t a₁) (g.2.2.2.2.2.2.2.2 i t a₂),
    acceleration hk (h.1.trans g.1.symm) (h.2.2.2.2.2.2.1.trans g.2.2.2.2.2.2.1.symm)
      ap x y r ?_,?_⟩
  · rw [h.2.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,h.2.2.1]
    exact B.hE_lip_global _ _ _
  · have u : 0 ≤ W := leafW_nonneg hk X Y ap t
    have z : a^2*(B₁+B₂) ≤ 2*C := by rw [mul_add,two_mul]; exact add_le_add p q
    rw [le_div_iff₀ ap]
    linarith [mul_le_mul_of_nonneg_right z u]

end
end CoulombR12.LeafDetails
