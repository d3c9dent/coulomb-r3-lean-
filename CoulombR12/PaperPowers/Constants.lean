import CoulombR12.PaperPowers.Separation
import CoulombR12.Exponents.Ranks

/-! The fixed hierarchy and the choice of rank cutoffs for the manuscript proof. -/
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

/-- R12 fixed powers, including the intermediate launch margin. -/
theorem launch_constants (n : ℕ) :
    Monitor.h₀ = 10^(-5:ℤ) ∧ LaunchTest.fine n = (n:ℝ)^(-(499/1000:ℝ)) ∧
    LaunchTest.coarse n = (n:ℝ)^(-(1/1000:ℝ)) ∧
    LaunchTest.tolerance n = (n:ℝ)^(-Initial.regularity) ∧
    Initial.regularity = 10^(-12:ℤ) ∧ Initial.ud = 10^(-15:ℤ) ∧
    Fan.η = 10^(-18:ℤ) ∧
    ((n:ℝ)^(-(0.4992:ℝ))) = (n:ℝ)^(-(4992/10000:ℝ)) := by
  norm_num [Monitor.h₀,LaunchTest.fine,LaunchTest.coarse,LaunchTest.tolerance,
    Initial.regularity,Initial.ud,Fan.η]

theorem cut_constants :
    d₀ = 10^(-6:ℤ)*Fan.η ∧ Fan.γ₀ = 10^(-7:ℤ)*Fan.η ∧ Fan.β₀ = Fan.γ₀/2 ∧
    Fan.α₀ = 10^(-5:ℤ)*Fan.β₀ ∧ μ₀ = d₀/100 ∧ μ₁ = 10^(-6:ℤ)*μ₀ ∧
    ι₀ = μ₀/100 ∧ Tree.initial = Fan.η/100 ∧ Monitor.α₀ = Fan.α₀ := by
  norm_num [d₀,Fan.η,Fan.γ₀,Fan.β₀,Fan.α₀,μ₀,μ₁,ι₀,Tree.initial,Monitor.α₀]

lemma room : 0 < μ₁ ∧ μ₁ ≤ Fan.α₀ ∧ μ₁ ≤ Initial.ud ∧ 0 < Tree.initial :=
  by norm_num [μ₁,μ₀,d₀,Fan.η,Fan.α₀,Fan.β₀,Fan.γ₀,Initial.ud,Tree.initial]

/-- Given only the coarse path cutoff, the large rank cutoffs are
chosen without any of the subsequent parameters. -/
theorem cutoff (M₀ : ℕ) :
    ∃ r K : ℕ, Ranks.Enough r ∧ 10 ≤ K ∧ 10^4*(Ranks.limit r M₀:ℝ)/d₀ < K ∧
      4/(K:ℝ) < Fan.α₀/2 ∧ 2/Tree.initial ≤ K := by
  obtain ⟨r,K,a,b,c,d,f⟩ := Exponents.ranks M₀
  refine ⟨r,K,a,b,c,?_,?_⟩
  · rw [cut_constants.2.2.2.2.2.2.2.2] at d
    linarith only [d,Fan.α₀_pos]
  rw [div_le_iff₀ room.2.2.2]
  have eq : Opening.rate = Tree.initial := by
    norm_num [Opening.rate,Tree.initial,Fan.η]
  rw [eq] at f
  exact f.trans_eq (mul_comm ..)

end
end CoulombR12.PaperPowers
