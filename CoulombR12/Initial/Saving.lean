import CoulombR12.Initial.Conditional

/-! A single bound for a branch with its 1/Q cost still unpaid.
The factor Q on the right will cancel that cost. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}


def saved (ψ : ℝ) := -1+2*ψ-2*ud

theorem small_price (F : FlowData a T) (np : 0 < N)
    (q : 0 ≤ Q) (small : Q ≤ N^(-ud)) :
    firstFee F R * N^(-1+2*ψ) * Q^3 ≤ price F R * N^(saved ψ) * Q := by
  have h := pow_le_pow_left₀ q small 2
  rw [← Real.rpow_mul_natCast np.le,show -ud*↑(2:ℕ) = -(2*ud) by push_cast; ring] at h
  rw [saved,sub_eq_add_neg,Real.rpow_add np (-1+2*ψ),pow_succ]
  have a : firstFee F R ≤ price F R := le_max_left ..
  exact (mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity))
    (mul_le_mul_of_nonneg_right h q) (by positivity)
      (mul_nonneg (price_nn ..) (by positivity))).trans_eq (by ring)

theorem fast_price (F : FlowData a T) (nl : 1 ≤ (n:ℝ)) (_rh : 1 ≤ R)
    (big : (n:ℝ)^(-ud) ≤ Q) :
    secondFee F R * (n:ℝ)^(-1+2*ψ) * LaunchTest.tolerance n ≤
      price F R * (n:ℝ)^(saved ψ) * Q := by
  have np := zero_lt_one.trans_le nl
  have h : LaunchTest.tolerance n ≤ (n:ℝ)^(-(2*ud)) * Q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left big (by positivity))
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nl (show -regularity ≤ _ by linarith [spare,ud_pos])
  have a : secondFee F R ≤ price F R := le_max_right ..
  rw [saved,sub_eq_add_neg,Real.rpow_add np (-1+2*ψ)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity))
    h (Real.rpow_nonneg np.le _) (mul_nonneg (price_nn ..) (by positivity))).trans_eq (by ring)

theorem branch_bound (F : FlowData a T) (rh : 1 ≤ R) (pp : 0 < ψ) (small : ψ ≤ ud) :
    ∀ᶠ n : ℕ in atTop, ∀ {K K' : Set PhasePoint} {L D : ℝ} {k : ℕ} {z : PhasePoint},
      K ⊆ closedBall 0 R → Parent F K K' L D k n z →
        ∀ Q, cutoff n ψ ≤ Q → Q ≤ 1 →
        volume (branch F n ψ K Q z) ≠ ⊤ ∧ volume.real (branch F n ψ K Q z) ≤
          price F R * (n:ℝ)^(saved ψ) * Q := by
  filter_upwards [fits F small,eventually_ge_atTop 1] with n g h K K' L D k z kr par Q q t
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le l
  have qp := (cutoff_pos np ψ).trans_le q
  rcases le_total Q ((n:ℝ)^(-ud)) with u|u
  · have c := ordinary_cap (ψ:=ψ) F z np qp rh kr
    exact ⟨c.1,c.2.trans (small_price F np qp.le u)⟩
  · have c := improved_cap F l pp q t rh kr (g Q u) par
    exact ⟨c.1,c.2.trans (fast_price F l rh u)⟩

end
end CoulombR12.Initial
