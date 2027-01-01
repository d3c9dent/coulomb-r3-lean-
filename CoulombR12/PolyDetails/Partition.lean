import CoulombR12.PolyDetails.Price
import CoulombR12.PolyDetails.Radii

/-! One pair of constants for all group sizes and precisions, including a singleton and all labelled classes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem partition (K : ℕ) (L G A E : ℝ)
    (lp : 0 ≤ L) (gp : 0 ≤ G) (ap : 0 < A) (ep : 0 ≤ E) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧
    ∀ k ≤ K, ∀ X : TestGroup k, X.L₀ = L → X.G = G → X.C₀ = A → X.Emax = E →
    ∀ δ : ℝ, X.N⁻¹ ≤ δ →
      (∀ m j, j < 2^m → value X m j ≤ C*X.N^2) ∧
      (∀ p ∈ nodes X δ C, (p.1:ℝ) ≤ (1 / Real.log 2 + 1)*Real.log X.N) ∧
      ((nodes X δ C).card:ℝ) ≤ D*(Real.log X.N + δ⁻¹) ∧
      (∀ p ∈ leaves X δ C, mesh X p.1 ≤ δ ∧ mesh X p.1^2*value X p.1 p.2 ≤ C) ∧
      (∀ t ∈ Icc 0 X.t₁, ∃ p ∈ leaves X δ C, t ∈ dyadInterval X.t₁ p.1 p.2) ∧
      (∀ p ∈ leaves X δ C, ∀ q ∈ leaves X δ C, p ≠ q → Disjoint (inner X.t₁ p) (inner X.t₁ q)) ∧
      (X.t₁ = 0 → leaves X δ C = {(0,0)}) := by
  obtain ⟨T,tp,w⟩ := TestGroup.lemma_1_2 K L G A E lp gp ap ep
  obtain ⟨M,bad⟩ := exists_bad_dyadic_card_le K L G A E lp gp ap ep
  let C := 1 + L + (K:ℝ)^2*T^3
  have cp : 1 ≤ C := by unfold C; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right lp) (by positivity)
  have log2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C,nodePrice L M,cp,by unfold nodePrice; positivity,?_⟩
  intro k hk X l g a e δ low
  have inv := (w k hk X l g a e).2.2.1
  have bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2 := by
    intro m j hj
    refine (scale_bound tp.le inv (dyadicLeft_le_right (horizon X) _ _) (dyad_sub X hj)).trans ?_
    unfold C
    rw [l]
    gcongr
  refine ⟨bound,fun p h => (Nat.cast_le.mpr (valid low bound h).1).trans (depth_log X),
    ?_,?_,fun _ ht => cover low bound ht,fun _ hp _ hq ne => disjoint low bound hp hq ne,
    fun z => (singleton low bound z).2.2⟩
  · rw [←l]
    exact node_price X low bound cp M
      (fun s m h => bad k hk X l g a e s m (by rwa [←l]))
  · intro p h
    obtain ⟨h,j⟩ := Finset.mem_filter.mp h
    exact leaf low (bound _ _ (valid low bound h).2) j

end
end CoulombR12.PolyDetails
