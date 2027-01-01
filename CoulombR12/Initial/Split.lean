import CoulombR12.Initial.Ticket

/-! The slow part can be paid at the scale floor. The other part is
bounded with the improved estimate on the parent, before deleting it. -/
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

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

def near (N ψ : ℝ) (z : PhasePoint) := Prod.mk z ⁻¹' slow N (cutoff N ψ)

theorem near_meas (N ψ : ℝ) (z : PhasePoint) : MeasurableSet (near N ψ z) :=
  (measurable_const.prodMk measurable_id) (slow_meas N _)

theorem slow_payment (B : IntervalBackground) (z : PhasePoint) (np : 0 < N)
    (s : cutoff N ψ < 1) :
    (∫⁻ _ in near N ψ z, ENNReal.ofReal (N^(1/3:ℝ)) ∂law B) ≤
      ENNReal.ofReal (toll B * N^(-5/3+60*ψ)) := by
  have a : (law B).real (near N ψ z) ≤ toll B * cutoff N ψ ^ 6 :=
    slow_bound B z (cutoff_pos np ψ).le s
  rw [setLIntegral_const,← ofReal_measureReal (measure_ne_top (law B) _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ N^(1/3:ℝ))).trans_eq ?_
  rw [mul_left_comm,cutoff,← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
  push_cast
  ring_nf

theorem split_fee (F : FlowData a T) (N ψ : ℝ) (z : PhasePoint) (sz : J ⊆ K) (mk : MeasurableSet K) :
    (∫⁻ w, ticketFee F N ψ J (w,z) ∂law F.extended) ≤
      (∫⁻ _ in near N ψ z, ENNReal.ofReal (N^(1/3:ℝ)) ∂law F.extended) +
      ∫⁻ w in promise F N ψ K z, reciprocal N z w ∂law F.extended := by
  rw [← lintegral_indicator (near_meas ..),← lintegral_indicator (promise_meas F N ψ mk z),
    ← lintegral_add_left ((measurable_const).indicator (near_meas N ψ z))]
  apply lintegral_mono
  intro w
  dsimp only
  by_cases t : (w,z) ∈ ticket F N ψ J
  · rw [ticketFee,indicator_of_mem t]
    by_cases b : speed N w z ≤ cutoff N ψ
    · have h : w ∈ near N ψ z := (flip_speed N z w).trans_le b
      rw [charge,ite_eq_left b,indicator_of_mem h]
      exact le_self_add
    · have h : w ∈ promise F N ψ K z := ⟨sz t.1,sz t.2.1,lt_of_not_ge b,t.2.2⟩
      rw [charge,ite_eq_right b,indicator_of_mem h]
      exact le_add_self
  · rw [ticketFee,indicator_of_notMem t]; exact bot_le
end
end CoulombR12.Initial
