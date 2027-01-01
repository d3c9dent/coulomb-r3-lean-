import CoulombR3.Section1.Occupation
import CoulombR3.Section1.Weights

/-! One cover constant works for both alternatives of p:occupation. Integrate the additive force over the closed interval J. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BlockSecants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {k m : ℕ} {X : TestGroup k} {Y : TestGroup m} {x y : R3}
  {i j : Fin k} {a b : Fin m} {A₀ L G E R s t p Q N T : ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem proposition_occupation (K : ℕ) (L G M a : ℝ)
    (lp : 0 ≤ L) (gp : 0 ≤ G) (mp : 0 ≤ M) (ap : 0 < a) :
    ∃ C : ℕ, ∀ k ≤ K, ∀ (S : GroupSystem k) (p Q : ℝ), S.L₀ = L →
      ((S.t₁-S.t₀ ≤ 1 ∧ a*S.N^(-(1/3:ℝ)) ≤ Q) ∨ (L = 0 ∧ G = 0 ∧ 0 < Q)) →
      a/(S.N*Q^2) ≤ p →
      (∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ G*S.N^(-(1/3:ℝ))) →
      (∀ i, (∫ t in S.J, ‖S.B i t‖) ≤ M*Q) →
      ∀ i j : Fin k, i ≠ j →
      ∃ (m : ℕ) (I : Fin m → ℝ × ℝ), m ≤ C ∧
        (∀ r, (I r).1 ≤ (I r).2 ∧ (I r).2-(I r).1 ≤ p/Q) ∧
        {t ∈ S.J | S.r i j t ≤ p ∧
          (Q ≤ ‖S.v i t-S.v j t‖ ∨ (S.sim i j ∧ S.N*Q^2*S.r i j t ≤ 1))} ⊆
          ⋃ r, Icc (I r).1 (I r).2 := by
  choose C good using fun k => occupation_ind k L G a lp gp ap M mp
  refine ⟨∑ k ∈ Finset.range (K+1), C k,?_⟩
  intro k hk S p Q l h r g d i j ij
  have qp : 0 < Q := h.elim
    (fun u => (mul_pos ap (Real.rpow_pos_of_pos S.hN _)).trans_le u.2) (fun u => u.2.2)
  have v (u : Fin k) : ∫ t in S.t₀..S.t₁, ‖S.B u t‖ ≤ M*Q := by
    rw [intervalIntegral.integral_of_le S.ht,←integral_Icc_eq_integral_Ioc]
    exact d u
  have y := good k S p Q l qp r g v (h.elim Or.inr (fun z => Or.inl ⟨z.1,z.2.1⟩)) i j ij
  exact y.mono_card (Finset.single_le_sum (f:=C) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

end
end CoulombR12.BlockSecants
