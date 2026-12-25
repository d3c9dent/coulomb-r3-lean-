import CoulombR3.Section4.QuadraticBalls
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


def spacing (B : ExtendedBackground) := (1+2*massConst B)⁻¹
lemma spacing_pos (B : ExtendedBackground) : 0 < spacing B := by
  have := const_nn B
  unfold spacing; positivity

lemma enough (B : ExtendedBackground) (np : 0 < (n:ℝ)) :
    (n:ℝ) * (massConst B * (spacing B * (n:ℝ)^(-(1/6:ℝ)))^6) ≤ 1/2 := by
  have hp := spacing_pos B
  have a := const_nn B
  have l : spacing B ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have q : spacing B ^ 6 ≤ spacing B := pow_le_of_le_one hp.le l (by decide)
  have b : massConst B * spacing B ≤ 1/2 := by
    rw [spacing,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  rw [mul_pow,← Real.rpow_mul_natCast np.le,show -(1/6:ℝ)*(↑(6:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left q a).trans b)
  field_simp

/-- (emprate), deterministic lower bound. This holds for arbitrary positions,
including coincident atoms and configurations outside the good event. -/
theorem lower [NeZero n] (x : State n) (ht : t ∈ Icc 0 B.T) :
    (spacing B/2) * (n:ℝ)^(-(1/6:ℝ)) ≤ w2 (empirical x) (phaseDensity (B.f t)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have cp := spacing_pos B
  have := B.hf_prob t ht
  have hs := min_cost x _ (supports ht) (by positivity)
    (margin ht x (by positivity) (enough B np))
  have nn : 0 ≤ w2 (empirical x) (phaseDensity (B.f t)) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (spacing B * (n:ℝ)^(-(1/6:ℝ)))]

end
end CoulombR3.Section4.Quadratic
