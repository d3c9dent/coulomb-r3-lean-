import CoulombR12.ExactScales.Weight

/-! Tight detected product on an arbitrary test group. Adapted from Fan.Present with the earlier threshold used by the fan argument removed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

theorem group_hit (k_star : ℕ) (L₀ G C₀ Emax A0 : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) (hA0 : 0 < A0) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ T : ℝ, 0 < T → TG.t₁ ≤ T →
            N0 ≤ TG.N →
            TG.N ^ (-α₀) ≤ totalWeight TG i j T A0 →
            ∃ t ∈ TG.J, TG.r i j t * TG.qScale i j t ≤ target TG.N := by
  obtain ⟨C, hCpos, hmom⟩ :=
    TestGroup.totalWeight_rq_second_moment k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  obtain ⟨M,m,pay⟩ := miss A0 C hA0 hCpos
  refine ⟨M,m,?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T hT hsT hN hw
  by_contra hmiss
  have hb0 : 0 < target TG.N := Real.rpow_pos_of_pos TG.hN _
  have hle : ∀ t ∈ TG.J, target TG.N ≤ TG.r i j t * TG.qScale i j t := by
    intro t ht
    have hnot : ¬ TG.r i j t * TG.qScale i j t ≤ target TG.N := by
      intro hbad
      exact hmiss ⟨t, ht, hbad⟩
    exact (not_le.mp hnot).le
  have hmom' :=
    hmom k hk TG hL₀_eq hG_eq hC₀_eq hE_eq i j hsim T A0 (target TG.N) hT hA0 hsT hb0 hle
  let L : ℝ := Real.log TG.N
  have hLgt : 1 < L := one_lt_log_of_three_le TG.hN3
  have hL1 : 1 ≤ L := le_of_lt hLgt
  have hceil : (blockCount TG.N : ℝ) ≤ L + 1 := by
    unfold blockCount
    exact (Nat.ceil_lt_add_one
      (Real.log_nonneg (by linarith [TG.hN3] : (1 : ℝ) ≤ TG.N))).le
  have hm : 1 + (blockCount TG.N : ℝ) ≤ 3 * L := by
    have h12 : L + 2 ≤ 3 * L := by linarith
    linarith
  have hbudget :=
    rq_moment_le_present_budget (A0 := A0) (C := C) (L := L)
      (m := (blockCount TG.N : ℝ)) (N := TG.N) hA0 hL1 TG.hN hm
  have hmoment : totalWeight TG i j T A0 * target TG.N ^ 2 ≤
      (2 + (C + 1)) * L ^ 3 / (A0 * TG.N) := hmom'.trans hbudget
  exact pay _ hN _ hw hmoment

end
end CoulombR12.ExactScales
