import CoulombR3.Section4.RatesRanks
import CoulombR12.Scales.Floor
import CoulombR12.Tree.Field

/-! Uniformity of the two global rank cutoffs and of the choice of α in R12. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PaperPowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section4.Rates (below linear coarseRank lastRank positive)
open CoulombR12.Tree (d₀ μ₀ μ₁ ι₀)
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {K G R J₀ i j : ℕ} {δ δ' lam α ψ ε τ ν e : ℝ}

/-- The two first crossing indices are independent of the positive
Markov exponent. It is possible to fix both before choosing any loss. -/
theorem stable (h : 10 ≤ K) (p : 0 < δ) (u : δ < 1/10) :
    coarseRank h δ = coarseRank h (1/20) ∧ lastRank h δ = lastRank h (1/20) := by
  have l := (rank_range29 h p u).1
  have a := rank_range29 h (by norm_num : (0:ℝ)<1/20) (by norm_num)
  have b := (rank_range29 h p u).2.2
  have go (x y t : ℝ) (m : K ≤ firstRank (K:=K) (by omega) y t) :
      firstRank (K:=K) (by omega) x t ≤ firstRank (K:=K) (by omega) y t := by
    let v := firstRank (K:=K) (by omega) y t
    have r : rankThreshold K x v ≤ t := by
      rw [rankThreshold_eq_top K (by omega) _ _ m,
        ← rankThreshold_eq_top K (by omega) y _ m]
      exact (first_spec _ _ _).1
    exact le_of_not_gt fun g => (not_lt_of_ge r) ((first_spec _ _ _).2 v g)
  unfold coarseRank lastRank
  exact ⟨le_antisymm (go _ _ _ a.1.le) (go _ _ _ l.le),
    le_antisymm (go _ _ _ (by obtain ⟨q,_,s⟩ := a; omega)) (go _ _ _ (by omega))⟩

/-- Positive uniform threshold gap, first independent of δ and then
uniform over the finite range of indices. -/
theorem drop (h : 10 ≤ K) (p : 0 < δ) (j : ℕ) :
    min (1/(K:ℝ)) (rankThreshold K (1/20) j - rankThreshold K (1/20) (j+1)) ≤
      rankThreshold K δ j - rankThreshold K δ (j+1) := by
  by_cases a : j < K
  · refine (min_le_left ..).trans ?_
    have kp : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
    simp only [rankThreshold, ite_eq_left a.le, ite_eq_left (show j+1 ≤ K by omega),
      Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  have b := le_of_not_gt a
  apply le_trans (min_le_right ..)
  rw [rankThreshold_eq_top K (by omega) δ j b,rankThreshold_eq_top K (by omega) δ (j+1) (by omega),
    rankThreshold_eq_top K (by omega) (1/20) j b,
    rankThreshold_eq_top K (by omega) (1/20) (j+1) (by omega)]

theorem gaps (h : 10 ≤ K) (m : ℕ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∀ j < m,
      a < rankThreshold K δ j - rankThreshold K δ (j+1) := by
  have b : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range m,
      a < rankThreshold K (1/20) j - rankThreshold K (1/20) (j+1) :=
    (Finset.eventually_all _).mpr fun j _ =>
      below (rank_step29 h (by norm_num : (0:ℝ)<1/20) (by norm_num) j).1
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  filter_upwards [b,below (by positivity : 0 < 1/(K:ℝ))] with a c d δ p j l
  exact (lt_min d (c j (Finset.mem_range.mpr l))).trans_le (drop h p j)

end
end CoulombR12.PaperPowers
