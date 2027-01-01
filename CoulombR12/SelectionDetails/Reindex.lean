import CoulombR3.Section2.DominantBoundary

/-! Full sums for positive and negative rank shifts of the tilted family, with zero extension outside [0,R]. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

variable {W : ConnStampedSubgraph G (Fin m) → ℝ}

def up (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ)
    (R : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  ∑ g ∈ Finset.range (R+1), if g+j ≤ R then a g * specifiedRankSum F A W (g+j) else 0

def down (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ)
    (R : ℕ) (a s : ℕ → ℝ) (i : ℕ) :=
  ∑ g ∈ Finset.range (R+1), a g * s g * specifiedRankSumInt F A W ((g:ℤ)-i)

lemma reindex (s : Finset ℕ) (h : ℕ → ℕ) (inj : Set.InjOn h ↑s)
    (sub : ∀ g ∈ s, h g ≤ R) (z : ℕ → ℝ) (hz : ∀ g, 0 ≤ z g)
    (f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (cost : ∀ g ∈ s, f g ≤ a * z (h g)) :
    ∑ g ∈ s, f g ≤ a * ∑ g ∈ Finset.range (R+1), z g := by
  have contained : s.image h ⊆ Finset.range (R+1) := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sub g hg))
  refine (Finset.sum_le_sum cost).trans ?_
  rw [←Finset.mul_sum,←Finset.sum_image inj]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg contained
    (fun g _ _ => hz g)) ha

theorem up_tilt (F : Finset (Sym2 V)) (A : G.Subgraph) (hw : ∀ X, 0 ≤ W X)
    (hn : 0 < N) (α : ℝ) (q R j : ℕ) :
    up F A W R (tilt29 N α q) j ≤
      N^(-α*(j:ℝ))*selectionZ F A R (tilt29 N α q) W := by
  unfold up selectionZ
  rw [←Finset.sum_filter]
  refine reindex _ (fun g => g+j) (fun _ _ _ _ e => Nat.add_right_cancel e)
    (fun _ hg => (Finset.mem_filter.mp hg).2) _
    (fun i => mul_nonneg (by unfold tilt29;positivity) (specifiedRankSum_nonneg hw _)) _
    (by positivity) ?_
  intro g _
  rw [←mul_assoc]
  unfold tilt29
  rw [← Real.rpow_add hn,Nat.cast_add]
  exact le_of_eq (by ring_nf)

theorem down_tilt (F : Finset (Sym2 V)) (A : G.Subgraph) (hw : ∀ X, 0 ≤ W X)
    (hn : 1 < N) (hp : 0 < α) (q R K i : ℕ) (hi : i ≤ 2) :
    down F A W R (tilt29 N α q) (fun _ => N^(-4*α)) i ≤
      N^(-min (1/(K:ℝ)) (2*α))*selectionZ F A R (tilt29 N α q) W := by
  have np : 0 < N := by linarith
  let a := tilt29 N α q
  let z := specifiedRankSum F A W
  have eq : down F A W R a (fun _ => N^(-4*α)) i =
      ∑ g ∈ Finset.range (R+1) with i ≤ g, a g * N^(-4*α) * z (g-i) := by
    rw [down,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    unfold specifiedRankSumInt
    by_cases hi : i ≤ g
    · simp only [hi,show (0:ℤ) ≤ (g:ℤ)-i by omega,↓reduceIte,
        show ((g:ℤ)-i).toNat = g-i by omega,z]
    · simp [hi]
  rw [eq,selectionZ]
  refine reindex _ (fun g => g-i) ?_ ?_ _
    (fun k => mul_nonneg (by unfold tilt29;positivity) (specifiedRankSum_nonneg hw _)) _
    (by positivity) ?_
  · intro g hg l hl e
    have gh := (Finset.mem_filter.mp hg).2
    have lh := (Finset.mem_filter.mp hl).2
    dsimp at e
    omega
  · intro g hg
    have x := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
    omega
  · intro g hg
    have ig := (Finset.mem_filter.mp hg).2
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (specifiedRankSum_nonneg hw _)
    unfold a tilt29
    rw [← Real.rpow_add np,← Real.rpow_add np,Nat.cast_sub ig]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    have s := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ 2 by exact_mod_cast hi) hp.le
    linarith only [s,min_le_right (1/(K:ℝ)) (2*α)]

end
end CoulombR12.SelectionDetails
