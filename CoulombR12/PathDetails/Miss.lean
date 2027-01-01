import CoulombR12.PathDetails.Pulse

/-! Uniform strict inequality below the presence threshold, with the full pulse integral. -/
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

open EncounterMoment

theorem missed (k₀ : ℕ) (L G C₀ M A : ℝ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (hc : 0 < C₀) (hm : 0 ≤ M) (hp : 0 < A) :
    ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧ ∀ (k : ℕ), k ≤ k₀ → ∀ P : TestGroup k,
    P.L₀ = L → P.G = G → P.C₀ = C₀ → P.Emax = M → N₀ ≤ P.N →
    ∀ i j, P.sim i j → ∀ T a : ℝ, 0 < T → P.t₁ ≤ T → 0 < a →
    (∀ t ∈ P.J, Fan.inner P.N ≤ P.r i j t * P.qScale i j t) →
    P.totalWeight i j T A ≤ ((Fan.inner P.N)^2)⁻¹ * (moment P i j T a A).toReal ∧
    ((Fan.inner P.N)^2)⁻¹ * (moment P i j T a A).toReal ≤
      C * Real.log P.N ^ 3 / (A * P.N * (Fan.inner P.N)^2) ∧
    C * Real.log P.N ^ 3 / (A * P.N * (Fan.inner P.N)^2) < P.N^(-α₀) := by
  obtain ⟨C,hC,bound⟩ := second k₀ L G C₀ M hl hg hc hm
  obtain ⟨n,hn,small⟩ := Fan.eventually_fan_present_below A C hp hC.le
  obtain ⟨n',_,grow⟩ := Fan.eventually_log_le_inner_power
  refine ⟨2+C,max n n',by linarith,hn.trans (le_max_left ..),?_⟩
  intro k hk P hL hG hC₀ hM hN i j ij T a tp st ap miss
  rw [dates] at miss
  have np := P.hN
  have lp := log_pos_of_three_le P.hN3
  refine ⟨weight_of_miss ij tp st ap hp (inner_pos np) miss,?_,
    small _ (le_trans (le_max_left ..) hN) _ lp.le (grow _ (le_trans (le_max_right ..) hN))⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (bound k hk P hL hG hC₀ hM i j ij T a A tp st ap hp)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have e : C * Real.log P.N ^ 3 / (A*P.N) ≤ (2+C) * Real.log P.N ^ 3 / (A*P.N) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_left (h.trans e) (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by ring)

end
end CoulombR12.PathDetails
