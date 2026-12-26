import CoulombR3.Section4.QuadraticLabel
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


def upperConst (B : ExtendedBackground) :=
  Real.sqrt (2 + 4*factor B^2*Averages.prefactor B)

lemma upperConst_pos (B : ExtendedBackground) : 0 < upperConst B := by
  unfold upperConst Averages.prefactor
  positivity

def observed (B : ExtendedBackground) (x : State n) (t : ℝ) :=
  w2 (empirical (run x t)) (phaseDensity (B.f t))

def rates (B : ExtendedBackground) (x : State n) :=
  ∀ t ∈ Icc 0 B.T, (spacing B/2)*(n:ℝ)^(-(1/6:ℝ)) ≤ observed B x t ∧
      observed B x t ≤ upperConst B * (n:ℝ)^(-(1/6:ℝ))

/-- (emprate) holds at all times on a single event. -/
theorem empirical_rate [NeZero n] (S : Background.Solution a T) (small : ε < 1/12)
    (h : Rates.Good S.extended C c ε x)
    (init : Averages.initialD S.extended x ≤ Averages.prefactor S.extended *
      (n:ℝ)^(-(1/3:ℝ))) : rates S.extended x := by
  intro t ht
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have l := Real.rpow_le_rpow_of_exponent_le u (show -1+ε ≤ -(1/3:ℝ) by linarith)
  refine ⟨lower (run x t) ht, le_of_sq_le_sq ?_ (mul_nonneg (upperConst_pos _).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  unfold upperConst
  rw [mul_pow,Real.sq_sqrt (by unfold Averages.prefactor;positivity),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n),show -(1/6:ℝ)*(↑(2:ℕ):ℝ) = -(1/3:ℝ) by norm_num]
  apply (lifted S h ht).trans
  rw [add_mul,mul_assoc (4*_)]
  exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left init (by positivity))

theorem high_rate (S : Background.Solution a T) (small : ε < 1/12)
    (h : High S.extended (fun _ => Rates.Good S.extended C c ε)) :
    High S.extended (fun _ => rates S.extended) := by
  apply (h.both (Averages.D_high _)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np x hx
  let : NeZero n := ⟨np.ne'⟩
  exact empirical_rate S small hx.1 hx.2

end
end CoulombR3.Section4.Quadratic
