import CoulombR12.RecordCover.Uniform

/-! The total size across all allowed group sizes, not just the size for each separate cardinality. Labels can be arbitrary maps, so the estimate includes all injections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RecordCover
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
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}
open TraversalDetails
variable {J : ℕ}

theorem records (B : VlasovBackground) (K : ℕ) :
    ∃ A P : ℝ, 0 < A ∧ 0 < P ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ s b δ : ℝ, 0 ≤ s → (n:ℝ)⁻¹ ≤ b → (n:ℝ)⁻¹ ≤ δ → δ ≤ 1 →
    ∃ U : Fin K → ℝ, (∑ k, U k) ≤ Real.exp (P*(Real.log n+δ⁻¹)) ∧
      ∀ k : Fin K, Tracks B (k.val+1) n s b δ A (U k) := by
  obtain ⟨A,R,ap,rp,h⟩ := by_size B K
  refine ⟨A,(K:ℝ)+R,ap,by positivity,?_⟩
  intro n hn s b δ sn nb nd du
  let z := Real.log n + δ⁻¹
  refine ⟨fun _ => Real.exp (R*z),?_,
    fun k => h n hn s b δ sn nb nd du _ (by omega) k.isLt⟩
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have dn := (inv_pos.mpr pn).trans_le nd
  have one : 1 ≤ z :=
    ((Real.lt_log_iff_exp_lt pn).mpr (Real.exp_one_lt_three.trans_le n3)).le.trans
      (le_add_of_nonneg_right (by positivity))
  have bound : (K:ℝ) ≤ Real.exp (K*z) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg K) one).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le

end
end CoulombR12.RecordCover
