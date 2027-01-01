import CoulombR12.StampDetails.Local

/-! At every vertex of the doubly pruned graph the printed rule is a valid allocation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} {s : Finset V} {a b c : V} {t : V → ℝ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}

theorem vertex (H : StampedSubgraph G (Fin m)) (v : V) :
    let N := subNhd (doublePrune H.sub) v
    let u := fun i => normStamp H s(v,i)
    ∃ μ, rule N u μ ∧ valid N u μ (vertexVariation H v) := by
  intro N u
  have bounds : ∀ i, 0 ≤ u i ∧ u i ≤ 1 :=
    fun i => ⟨normStamp_nonneg H _,normStamp_le_one H _⟩
  by_cases h3 : 3 ≤ N.card
  · have w : vertexVariation H v = (N.card:ℝ)-2 := by
      unfold vertexVariation
      rw [ite_eq_left h3]
    rw [w]
    exact high N u bounds h3
  by_cases h2 : N.card = 2
  · have hpair (i j : V) (hi : i ∈ N) (hj : j ∈ N) (d : i ≠ j) :
        vertexVariation H v = |u i-u j| := by
      apply vertexVariation_eq_pair H d
      exact (Finset.eq_of_subset_of_card_le (includes hi hj)
        (by rw [h2, Finset.card_pair d])).symm
    have w : vertexVariation H v ≤ 1 := by
      obtain ⟨i,j,d,eqn⟩ := Finset.card_eq_two.mp h2
      rw [hpair i j (by rw [eqn];simp) (by rw [eqn];simp) d,abs_le]
      constructor <;> linarith [(bounds i).1,(bounds j).1,(bounds i).2,(bounds j).2]
    let μ := fun i => if i ∈ N then vertexVariation H v/2 else 0
    have hμ : ∀ i ∈ N, μ i = vertexVariation H v/2 := by
      intro i hi
      simp [μ,hi]
    have z : ∑ w ∈ N, μ w = vertexVariation H v := by
      rw [Finset.sum_congr rfl hμ,Finset.sum_const,h2]
      norm_num
      ring
    refine ⟨μ,⟨by omega,?_,by omega⟩,?_,fun w hw => by simp [μ,hw],z,?_⟩
    · intro _ i j hi hj d w hw
      rw [hμ w hw,hpair i j hi hj d]
    · intro i
      by_cases hi : i ∈ N
      · rw [hμ i hi]
        constructor <;> linarith [vertexVariation_nonneg H v]
      · simp [μ,hi]
    · intro I sub
      have sz := Finset.card_le_card sub
      refine ⟨by omega,?_⟩
      intro i j hi hj d
      have ct := Finset.card_le_card (includes hi hj)
      rw [Finset.card_pair d] at ct
      rw [Finset.eq_of_subset_of_card_le sub (by omega),z,hpair i j (sub hi) (sub hj) d]
  · have e : vertexVariation H v = 0 := by
      unfold vertexVariation
      change (if N.card ≥ 3 then _ else if N.card = 2 then _ else _) = _
      simp [h3,h2]
    refine ⟨fun _ => 0,⟨fun _ _ => rfl,by omega,by omega⟩,
      fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl,by simp [e],?_⟩
    intro I sub
    have sz := Finset.card_le_card sub
    refine ⟨by omega,?_⟩
    intro i j hi hj d
    have ct := Finset.card_le_card (includes hi hj)
    rw [Finset.card_pair d] at ct
    omega

end
end CoulombR12.StampDetails
