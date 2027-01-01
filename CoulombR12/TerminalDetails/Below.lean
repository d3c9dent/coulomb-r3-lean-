import CoulombR12.TerminalDetails.Limits

/-! Below the split the prescribed impulse is little-o of the preliminary speed in both cases. The dyadic exponent and velocity bin can depend on N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TerminalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Returns Exceptional Asymptotics
open CoulombR12.Tree (μ₁)
open Initial (ud regularity)
open FirstEquality (power power_le power_plus)
open LaunchPrice (cut scale)
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size Scales.levels
variable {n J₀ : ℕ} {T C L D c p r q d x y v Q ψ τ ε b a δ G M N : ℝ}
    {K K' : Set PhasePoint} {X Y Z : Curve} {P : Density T}
    {w : Coordinates.Range}

open PaperPowers

theorem exponent (h : Earlier w J₀ ψ ε) (lo : b ≤ 1-Fan.η/6) :
    -(1/2:ℝ)+b/2 ≤ -Fan.η/12 ∧
    -(1/2:ℝ)+b/2+Fan.η/24 ≤ -(ψ/2)/10 ∧
    -(1/2:ℝ)+b/2+Fan.η/24 ≤ -2*μ₁ := by
  have u : 2*μ₁ < Fan.η/24 := by norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  have v := bounds h
  refine ⟨?_,?_,?_⟩ <;> linarith only [lo,u,v.1,v.2]

theorem below (h : Earlier w J₀ ψ ε) {b U Q : ℕ → ℝ}
    (z : ∀ᶠ n : ℕ in atTop, b n ≤ 1-Fan.η/6)
    (charge : ∀ᶠ n : ℕ in atTop, ‖U n‖ ≤ C * Real.log (n:ℝ)^r *
      (n:ℝ)^(-(1/2:ℝ)+b n/2))
    (speed : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(ψ/2)/10) ≤ M*Q n ∨ (n:ℝ)^(-2*μ₁) ≤ M*Q n) :
    U =o[atTop] Q := by
  let g := fun n : ℕ => -(1/2:ℝ)+b n/2+Fan.η/24
  have a := LaunchDetails.uniform_power (show 0 < Fan.η/24 by norm_num [Fan.η])
    (a:=fun n => -(1/2:ℝ)+b n/2) (b:=g) (Eventually.of_forall fun _ => le_rfl) C r
  have j : U =O[atTop] fun n : ℕ => C * Real.log (n:ℝ)^r *
      (n:ℝ)^(-(1/2:ℝ)+b n/2) := by
    apply isBigO_iff.mpr
    refine ⟨1,?_⟩
    filter_upwards [charge] with n u
    rw [one_mul]
    exact u.trans (Real.le_norm_self _)
  refine (j.trans_isLittleO a).trans_isBigO ?_
  apply isBigO_iff.mpr
  refine ⟨‖M‖,?_⟩
  filter_upwards [speed,z,eventually_ge_atTop 1] with n k l m
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast m
  have u := (exponent h l).2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ←norm_mul]
  refine le_trans ?_ (Real.le_norm_self _)
  rcases k with k|k
  · exact (Real.rpow_le_rpow_of_exponent_le nn u.1).trans k
  exact (Real.rpow_le_rpow_of_exponent_le nn u.2).trans k

end
end CoulombR12.TerminalDetails
