import CoulombR3.Section2.DominantArms

/-! Sum over all ordered lists, grouped by length, with no bound on the number of pieces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable {ι : Type*}

def words (s : Finset ι) : ℕ → Finset (List ι) :=
  Nat.rec {[]} fun _ u => (s ×ˢ u).image (fun p => p.1 :: p.2)

lemma in_words (s : Finset ι) (l : List ι) (h : ∀ a ∈ l, a ∈ s) :
    l ∈ words s l.length := by
  induction l with
  | nil => exact Finset.mem_singleton_self _
  | cons a l ih =>
    exact Finset.mem_image.mpr ⟨(a,l), Finset.mem_product.mpr
      ⟨h _ (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩,rfl⟩

lemma word_sum (s : Finset ι) (w : ι → ℝ) (n : ℕ) :
    ∑ l ∈ words s n, (l.map w).prod = (∑ i ∈ s, w i)^n := by
  induction n with
  | zero =>
    change ∑ l ∈ ({[]} : Finset (List ι)), (l.map w).prod = _
    simp
  | succ n ih =>
    have inj : Set.InjOn (fun p : ι × List ι => p.1 :: p.2) ↑(s ×ˢ words s n) := by
      intro a _ b _ he
      exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    rw [show words s (n+1) = (s ×ˢ words s n).image (fun p => p.1 :: p.2) from rfl,
      Finset.sum_image inj,Finset.sum_product,pow_succ',←ih,Finset.sum_mul]
    simp only [List.map_cons,List.prod_cons,Finset.mul_sum]

lemma val_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (l : List ι) :
    0 ≤ (l.map w).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact hw i

theorem words_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (hs : ∑ i ∈ s, w i < 1)
    (t : Finset (List ι)) (h : ∀ l ∈ t, ∀ a ∈ l, a ∈ s) :
    (∑ l ∈ t, (l.map w).prod) ≤ ∑' n : ℕ, (∑ i ∈ s, w i)^n := by
  have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  let ns := t.image List.length
  have hn : ∀ l ∈ t, List.length l ∈ ns := fun _ hl => Finset.mem_image_of_mem _ hl
  rw [←Finset.sum_fiberwise_of_maps_to hn]
  refine le_trans ?_ ((summable_geometric_of_lt_one h0 hs).sum_le_tsum ns
    (fun i _ => pow_nonneg h0 i))
  refine Finset.sum_le_sum fun n _ => ?_
  rw [←word_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => val_nonneg hw l)
  intro l hl
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hl
  rw [←b]
  exact in_words s l (h l a)

end
end CoulombR12.PieceDetails
