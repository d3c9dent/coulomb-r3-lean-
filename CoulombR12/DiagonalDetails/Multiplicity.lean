import CoulombR12.ExteriorResponse.Diagonal

/-! Multiplicity of the internal part of the support in the concatenated expansion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DiagonalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Propagation
open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Rules V} {J : Family V} {k : Kernel V} {R : ℕ}
  {s T B Y L : ℝ}
variable {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}

/-- One boundary family has at most two lifts, including the empty family. -/
lemma lifts {a b : V} {P : (⊤ : SimpleGraph V).Walk a b} (tr : Along r J P)
    (D' : Family V) :
    (J.powerset.filter fun D => outer r D = D').card ≤ 2 := by
  let Q := J.powerset.filter fun D => outer r D = D'
  have h : Q.card ≤ (inner r J).powerset.card := by
    refine Finset.card_le_card_of_injOn (inner r) ?_ ?_
    · intro D hD
      exact Finset.mem_powerset.mpr (Finset.inter_subset_inter
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1) (Finset.Subset.refl _))
    · intro D hD E hE he
      exact split_inj r (Prod.ext ((Finset.mem_filter.mp hD).2.trans
        (Finset.mem_filter.mp hE).2.symm) he)
  apply h.trans
  rw [Finset.card_powerset]
  exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) tr.oneInternal).trans_eq (pow_one _)

lemma front_scale {C U T F : ℝ} (R : ℕ) (hf : 1 ≤ F) :
    front C (U*F) T R ≤ front C U T R * F := by
  unfold front
  rw [mul_assoc _ _ F]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end
end CoulombR12.DiagonalDetails
