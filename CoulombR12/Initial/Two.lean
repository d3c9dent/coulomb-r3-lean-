import CoulombR12.Initial.Shells

/-! The integrated cost of a fast forecast. The velocity factors
cancel before summing the logarithmic number of bins. -/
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

theorem integrated (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W μ) (cp : 0 < c) (rh : 1 ≤ R) (p : 0 < ψ) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 R →
      Buffered S c n K →
        volume (forecast F n ψ K) ≠ ⊤ ∧ volume.real (forecast F n ψ K) ≤
          (n:ℝ)^(-2+4*ψ+η) := by
  have rp := zero_lt_one.trans_le rh
  have dp : 0 < 4 * R := by positivity
  have dl : 1 ≤ 4*R := by linarith
  filter_upwards [Chart.integrated_two_free h S (ends F) (lag_pos F) dp (half_pos ep)
    zero_lt_one cp,absorb_bins ((4*R)^2) (-2+4*ψ) ψ (sq_nonneg _) ep,
    eventually_ge_atTop (1:ℕ)] with n paid sums hn K m k buf
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le l
  have each (Q : ℝ) (lo : cutoff n ψ ≤ Q) (hi : Q ≤ 1) :
      volume (slice F n ψ K Q) ≠ ⊤ ∧ volume.real (slice F n ψ K Q) ≤
        (4*R)^2 * (n:ℝ)^(-2+4*ψ+η/2) := by
    have qp := (cutoff_pos np ψ).trans_le lo
    have ctrl := wide_control l p lo hi
    have ap : Q ≤ 4*R*Q := le_mul_of_one_le_left qp.le dl
    have bp : 0 < 4*R*Q := qp.trans_le ap
    have e := ctrl.2.trans (ap.trans (le_mul_of_one_le_left bp.le dl))
    obtain ⟨a,b⟩ := paid K m (k.trans (closedBall_subset_closedBall (by linarith : R ≤ 4*R)))
      buf 0 _ _ (4*R*Q) (by rw [Force.cost_zero]; exact bp.le) bp
      (mul_le_of_le_one_right dp.le hi) (wide_pos np qp) e ctrl.1 e
    have sub := sliced (F:=F) (ψ:=ψ) np qp rh k
    refine ⟨ne_top_of_le_ne_top a (measure_mono sub),
      (measureReal_mono sub a).trans (b.trans_eq ?_)⟩
    rw [Force.cost_zero,zero_div,add_zero,Real.one_rpow,mul_one,wide_four np qp]
  have x := sum_shells np (dyadic_cover F K l p) each
  exact ⟨x.1,x.2.trans sums⟩

theorem forecast_probability (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W μ) (cp : 0 < c) (rh : 1 ≤ R) (p : 0 < ψ) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 R →
      Buffered S c n K → ∀ i j : Fin n, i ≠ j →
      (samples F.extended (Fin n)).real {y | (y i,y j) ∈ forecast F n ψ K} ≤
        F.extended.Cf^2 * (n:ℝ)^(-2+4*ψ+η) := by
  filter_upwards [integrated F h S cp rh p ep] with n q K m k b i j ij
  have v := q K m k b
  exact (by_volume F.extended ij v.1).trans (mul_le_mul_of_nonneg_left v.2 (sq_nonneg _))

end
end CoulombR12.Initial
