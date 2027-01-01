import CoulombR12.RankDetails.Margin

/-! Uniform improvement for any finite indexing of the deletion list. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

/-- The margin is chosen before the graph, the indices and the scale. -/
theorem uniform (R : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ι : Type u} [Fintype ι] (K p g : ℕ)
      (j : ι → ℕ) (φ : ℕ → ℝ), 1 ≤ K → K ≤ g →
      0 < p → p ≤ 3*R → Fintype.card ι = p+1 →
      g ≤ R → (∀ i, K ≤ j i ∧ j i ≤ g) →
      (∑ i, (1 - cube g (j i))) < 1 →
      (∀ l, K ≤ l → l ≤ R → 0 < φ l) →
      (∀ l m, K ≤ l → l ≤ m → m ≤ R →
        φ m / (m:ℝ)^(1/3:ℝ) ≤ φ l / (l:ℝ)^(1/3:ℝ)) →
      (1+2*η)*p*φ g ≤ φ g * ∑ i, cube g (j i) ∧
      φ g * ∑ i, cube g (j i) ≤ ∑ i, φ (j i) := by
  obtain ⟨η,hη,h⟩ := gap R
  refine ⟨η,hη,?_⟩
  intro ι inst K p g j φ hK hKg hp hpR hc hg hj hd hφ hs
  let e := (Fintype.equivFinOfCardEq hc).symm
  have a := h p g (fun k => j (e k)) hp hpR hg (fun k => (hj _).2)
    (by rw [e.sum_comp (fun i => (1-cube g (j i)))];exact hd)
  rw [e.sum_comp (fun i => cube g (j i))] at a
  have b := hφ g hKg hg
  constructor
  · rw [mul_comm (φ g)]
    exact mul_le_mul_of_nonneg_right a b.le
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨lo,hi⟩ := hj i
    have l := rpow_div_of_scale φ hK lo hi hg (hφ _ lo (hi.trans hg)) b (hs _ _ lo hi hg)
    rw [mul_comm,cube,Real.div_rpow (by positivity) (by positivity)]
    exact (le_div_iff₀ b).mp l

end
end CoulombR12.RankDetails
