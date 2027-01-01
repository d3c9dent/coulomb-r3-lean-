import CoulombR12.Fan.Scales
import CoulombR3.Section2.PackLemma

/-! Packing constants, the average degree and the exact fraction of light balls. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

variable {α : Type*} [DecidableEq α]

set_option exponentiation.threshold 300 in
theorem threshold (n M : ℕ) :
    packK n M = 1 + 300*n*(1+299^2*M)^299 + (6*n).choose 2 * (1+299^2*M)^256 := rfl

theorem average (s : Finset α) (f : α → Option α) (h : s.Nonempty) :
    (↑(s.inf' h (packDeg s f)) : ℝ) ≤ (↑(∑ a ∈ s, packDeg s f a) : ℝ) / s.card ∧
    (↑(∑ a ∈ s, packDeg s f a) : ℝ) / s.card ≤ 2 := by
  have p : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have l : s.inf' h (packDeg s f) * s.card ≤ ∑ a ∈ s, packDeg s f a := by
      have aux : ∀ a ∈ s, s.inf' h (packDeg s f) ≤ packDeg s f a :=
        fun _ ha => Finset.inf'_le (packDeg s f) ha
      simpa [mul_comm] using Finset.sum_le_sum aux
    exact_mod_cast l
  · exact_mod_cast sum_packDeg_le_twice s f

omit [DecidableEq α] in
theorem light (balls : Finset α) (w : α → ℕ) (p : balls.Nonempty)
    (u : ∑ i ∈ balls, w i ≤ 2 * balls.card - 1) :
    let k := (balls.filter (fun i => w i ≤ 3)).card
    4*(balls.card-k) ≤ ∑ i ∈ balls, w i ∧ 2*balls.card + 1 ≤ 4*k ∧ balls.card < 2*k := by
  let H := balls.filter (fun i => ¬ w i ≤ 3)
  have lo : 4 * H.card ≤ ∑ i ∈ H, w i := by
    have l : ∀ i ∈ H, 4 ≤ w i := fun i h => Nat.lt_of_not_ge (Finset.mem_filter.mp h).2
    simpa [mul_comm] using Finset.sum_le_sum l
  have hi : ∑ i ∈ H, w i ≤ ∑ i ∈ balls, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => Nat.zero_le _
  have h : (balls.filter (fun i => w i ≤ 3)).card + H.card = balls.card :=
    Finset.card_filter_add_card_filter_not ..
  have c := Finset.card_pos.mpr p
  dsimp only
  omega

end
end CoulombR12.PathDetails
