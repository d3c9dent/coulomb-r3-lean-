import CoulombR12.Inflate.Budget

/-! Integrate deepest children first, conditioning on all variables outside the finite set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


variable {I X : Type} [DecidableEq I] [MeasurableSpace X] {s : Finset I}
    {ν : I → Measure X}
    {c : I → ℝ≥0∞} {w : I → (I → X) → ℝ≥0∞} {rank : I → ℕ} {p : I → X}

def product (s : Finset I) (w : I → (I → X) → ℝ≥0∞) (p : I → X) :=
  ∏ j ∈ s, w j p

structure Ordered (ν : I → Measure X) (rank : I → ℕ) (s : Finset I)
    (w : I → (I → X) → ℝ≥0∞) (c : I → ℝ≥0∞) : Prop where
  measurable : ∀ i ∈ s, Measurable (w i)
  past : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → rank i ≤ rank j →
    ∀ p x, w i (update p j x) = w i p
  cost : ∀ i ∈ s, ∀ p, (∫⁻ x, w i (update p i x) ∂ν i) ≤ c i

namespace Ordered
variable (b : Ordered ν rank s w c)
include b

lemma sub {a : Finset I} (h : a ⊆ s) : Ordered ν rank a w c :=
  ⟨fun _ i => b.measurable _ (h i),fun _ i _ j => b.past _ (h i) _ (h j),
    fun _ i => b.cost _ (h i)⟩

lemma all : Measurable (product s w) := Finset.measurable_prod _ b.measurable

lemma last {j : I} (hj : j ∈ s) (maximal : ∀ i ∈ s, rank i ≤ rank j) (p : I → X) :
    (∫⁻ x, product s w (update p j x) ∂ν j) ≤ c j * product (s.erase j) w p := by
  have eq : (fun x => product s w (update p j x)) =
      fun x => w j (update p j x) * product (s.erase j) w p := by
    funext x
    unfold product
    rw [←Finset.mul_prod_erase s _ hj]
    congr 1
    refine Finset.prod_congr rfl fun i m => ?_
    obtain ⟨ne,u⟩ := Finset.mem_erase.mp m
    exact b.past i u j hj ne (maximal i u) p x
  rw [eq,lintegral_mul_const _ (show Measurable (fun x => w j (update p j x))
    from (b.measurable j hj).comp (measurable_update p))]
  exact mul_le_mul_left (b.cost j hj p) _

variable [∀ i, SigmaFinite (ν i)]
theorem integrate (p : I → X) :
    lmarginal ν s (product s w) p ≤ ∏ i ∈ s, c i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|u
    · subst s; simp [product]
    obtain ⟨j,hj,v⟩ := Finset.exists_max_image s rank u
    have a := b.sub (Finset.erase_subset j s)
    have z := ih _ (Finset.erase_ssubset hj) a
    rw [lmarginal_erase' _ b.all hj,←Finset.mul_prod_erase s c hj]
    refine (lmarginal_mono (g:=fun y => c j * product (s.erase j) w y)
      (b.last hj v) p).trans ?_
    unfold lmarginal at z ⊢
    refine le_trans (le_of_eq ?_) (mul_le_mul_right z (c j))
    exact lintegral_const_mul _ (a.all.comp measurable_updateFinset)

end Ordered

end
end CoulombR12.Inflate
