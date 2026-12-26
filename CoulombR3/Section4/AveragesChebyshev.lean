import CoulombR3.Section4.QuadraticTransport
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}


open TreeVolume

lemma quotient_square (np : 0 < (n:ℝ)) (C a : ℝ) :
    C / n / ((n:ℝ)^a)^2 = C * (n:ℝ)^(-(1+2*a)) := by
  rw [←Real.rpow_mul_natCast np.le, Real.rpow_neg np.le,Real.rpow_add np,
    Real.rpow_one,show a * (↑(2:ℕ):ℝ) = 2*a by push_cast; ring]
  field_simp

lemma chebyshev {F : ∀ n : ℕ, State n → ℝ}
    (cp : 0 ≤ C) (hp : 0 < 1+2*a)
    (h : ∀ᶠ n : ℕ in atTop, MemLp (F n) 2 (samples B (Fin n)) ∧
      variance (F n) (samples B (Fin n)) ≤ C/n) :
    High B (fun n y => |F n y - ∫ x, F n x ∂samples B (Fin n)| ≤ (n:ℝ)^a) := by
  refine (Decay.power cp hp).mono ?_
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n b en
  have np : 0 < (n:ℝ) := by exact_mod_cast en
  have e := meas_ge_le_variance_div_sq b.1 (show 0 < (n:ℝ)^a by positivity)
  apply le_trans _ (e.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
    b.2 (sq_nonneg _)).trans_eq (quotient_square np C a))))
  exact measure_mono fun _ hx => (lt_of_not_ge hx).le

def prefactor (B : ExtendedBackground) := 1632*B.C0^2 + 1

lemma D_high (B : ExtendedBackground) :
    High B (fun n y => initialD B y ≤ prefactor B * (n:ℝ)^(-(1/3:ℝ))) := by
  have b := chebyshev (B:=B) (F:=fun _ => initialD B) (by positivity : 0 ≤ 64*B.C0^4)
    (by norm_num : (0:ℝ) < 1+2*(-(1/3:ℝ))) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n en
      let : NeZero n := ⟨en.ne'⟩
      exact ⟨(partition B n).1,(partition B n).2.2⟩)
  apply b.mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en y h
  let : NeZero n := ⟨en.ne'⟩
  unfold prefactor
  linarith [(partition B n).2.1,(abs_le.mp h).2]

end
end CoulombR3.Section4.Averages
