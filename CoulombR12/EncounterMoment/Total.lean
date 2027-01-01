import CoulombR12.EncounterMoment.Estimate

/-! The printed L³/(A₀N) second moment, before using Markov, including the singleton prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EncounterMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {k : ℕ} {P : TestGroup k} {i j : Fin k}
  {s b a T A r q C N d L : ℝ}
set_option synthInstance.maxSize 8192

theorem second (k₀ : ℕ) (L G C₀ M : ℝ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (hc : 0 < C₀) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k₀ → ∀ P : TestGroup k,
    P.L₀ = L → P.G = G → P.C₀ = C₀ → P.Emax = M →
    ∀ i j, P.sim i j → ∀ T a A : ℝ, 0 < T → P.t₁ ≤ T → 0 < a → 0 < A →
      moment P i j T a A ≤ ENNReal.ofReal (C * Real.log P.N ^ 3 / (A*P.N)) := by
  obtain ⟨C,hC,H⟩ := TestGroup.rq_moment_integral_le k₀ L G C₀ M hl hg hc hm
  refine ⟨2+(C+1),by linarith,?_⟩
  intro k hk P hL hG hC₀ hM i j ij T a A ht st ha hA
  have n := P.hN
  have l := log_pos_of_three_le P.hN3
  have mp := one_lt_log_of_three_le P.hN3
  have u : 1 + (blockCount P.N : ℝ) ≤ 3 * Real.log P.N := by
    unfold blockCount
    linarith [Nat.ceil_lt_add_one l.le]
  rw [product ij ht ha hA]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (rq_moment_le_present_budget (C:=C) hA mp.le n u)
  rw [one_div (A*_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := estimate ij ht st (C:=C) (H k hk P hL hG hC₀ hM i j ij)
  rw [add_div,add_assoc]
  exact add_le_add le_rfl e

end
end CoulombR12.EncounterMoment
