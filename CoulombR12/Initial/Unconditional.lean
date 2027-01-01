import CoulombR12.Initial.Net

/-! Integrate the first mark against the full pair law after deleting
the adjacent leaf. Keeping the unconditional exponent here is essential. -/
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

theorem pair_real (B : IntervalBackground) (m : MeasurableSet E) (g : volume E ≠ ⊤) :
    ((law B).prod (law B)).real E ≤ B.Cf^2 * volume.real E := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g) (pair_density B m)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

theorem slow_real (B : IntervalBackground) (l : 1 < N) (p : fineMark ψ) :
    ((law B).prod (law B)).real (slow N (cutoff N ψ)) ≤ toll B * N^(-2+60*ψ) := by
  have np := zero_lt_one.trans l
  refine (conditioned B (slow_meas ..) (fun z =>
    slow_bound B z (cutoff_pos np ψ).le (p.cut l))).trans_eq ?_
  rw [cutoff,← Real.rpow_mul_natCast np.le]
  push_cast
  ring_nf

theorem unconditional (F : FlowData a T) (p : fineMark ψ)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, J ⊆ inner F S n →
      ((law F.extended).prod (law F.extended)).real (ticket F n ψ J) ≤
        (n:ℝ)^(-2+61*ψ) := by
  have u : -2+60*ψ < -2+61*ψ := by linarith [p.1]
  have v : -2+4*ψ+ψ < -2+61*ψ := by linarith [p.1]
  filter_upwards [integrated F h S cp F.hc₀ p.1 p.1,absorb_pair
    (toll_nonneg F.extended) (sq_nonneg F.extended.Cf) u v,eventually_gt_atTop (1:ℕ)]
    with n x b l J g
  have q := x _ (inner_compact F S n) (inner_bound F S n) (buf n)
  have nm : 1 < (n:ℝ) := by exact_mod_cast l
  have sub : ticket F n ψ J ⊆ slow n (cutoff n ψ) ∪ forecast F n ψ (inner F S n) :=
    fun _ t => or_iff_not_imp_left.mpr fun a =>
      ⟨g t.1,g t.2.1,lt_of_not_ge a,t.2.2⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (slow_real F.extended nm p) ?_).trans b))
  exact (pair_real F.extended (forecast_meas F n ψ (inner_compact F S n).measurableSet) q.1).trans
    (mul_le_mul_of_nonneg_left q.2 (sq_nonneg _))
end
end CoulombR12.Initial
