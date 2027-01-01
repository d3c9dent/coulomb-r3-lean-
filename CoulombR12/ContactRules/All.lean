import CoulombR12.ContactRules.Double

/-! The four one-vertex rules use one constant before all scales and integration sets. The first estimate has no short-time restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ContactRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem lemma_two (B : IntervalBackground) (C L R : ℝ) (ln : 0 ≤ L) (rn : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-B.Tbar) B.T →
    ∀ X V Z U : ℝ → R3, Measurable X → Measurable V → Measurable Z → Measurable U →
    ∀ (p q : ℝ), 0 < p → 0 < q → ∀ left : Bool,
      (∫⁻ z, test J left C p q X V (position B z) (velocity B z) ∂phaseDensity (B.f 0)) ≤
        ENNReal.ofReal (M*q^2)*volume J ∧
      (B.Short J → ∀ b : ℝ, 0 < b →
        (∀ lam : ℝ, 0 < lam →
          (∫⁻ z, test J left C p q X V (position B z) (velocity B z) *
            (BTest J b lam (position B z) Z)^2 ∂phaseDensity (B.f 0)) ≤
          ENNReal.ofReal (M/b^2)*volume J) ∧
        ∀ p' q' : ℝ, 0 < p' → 0 < q' → q' ≤ 1 → ∀ right : Bool, (∀ t ∈ J, ‖X t-Z t‖ ≤ R) →
        (∀ lam : ℝ, 0 < lam →
          (∫⁻ z, BTest J b lam X (position B z) *
            test J right C p' q' (position B z) (velocity B z) Z U ∂phaseDensity (B.f 0)) ≤
          ENNReal.ofReal M*BTest J b 1 X Z) ∧
        (q ≤ 1 → (∀ t ∈ J, ∀ s ∈ J, ‖Z s-Z t‖ ≤ L*|t-s|) →
          let l := ratio p q p' q'
          (b ≤ l → (∫⁻ z, test J left C p q X V (position B z) (velocity B z) *
              test J right C p' q' (position B z) (velocity B z) Z U ∂phaseDensity (B.f 0)) ≤
            ENNReal.ofReal (M*b/(q*q'*l))*BTest J b (min 1 l) X Z) ∧
          (b ≤ p*q ∨ b ≤ p'*q' → b ≤ l ∧ M*b/(q*q'*l) ≤ M))) := by
  let A := enlarge B C
  let M := max 1 (max (max (single B C) (B.C_WB2 A)) (max (B.C_mixed A R) (B.C_WW A L R)))
  have mp : 0 < M := lt_max_of_lt_left zero_lt_one
  have l : max (single B C) (B.C_WB2 A) ≤ M := (le_max_left ..).trans (le_max_right ..)
  have r : max (B.C_mixed A R) (B.C_WW A L R) ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,mp,?_⟩
  intro J m d X V Z U hx hv hz hu p q pp qp left
  refine ⟨(one m d pp qp hx hv).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans l) (sq_nonneg q))) zero_le
  intro j b bp
  refine ⟨fun lam lp => (square m d j bp lp pp qp hx hv hz).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right ((le_max_right ..).trans l) (sq_nonneg b))) zero_le
  intro p' q' pp' qp' qu' right h
  refine ⟨fun lam lp => (mixed m d j bp lp pp' qp' qu' rn hx hz hu h).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ((le_max_left ..).trans r)) zero_le
  intro qu lip
  refine ⟨fun ok => (double m d j bp pp qp qu pp' qp' qu' ok ln rn hx hv hz hu lip h).trans ?_,
    coefficient bp qp qp' qu qu' mp.le⟩
  have den := (mul_pos qp qp').le
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans r) bp.le)
    (mul_nonneg den (bp.le.trans ok)))) zero_le

end
end CoulombR12.ContactRules
