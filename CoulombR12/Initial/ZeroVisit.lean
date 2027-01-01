import CoulombR12.Initial.Tight
import CoulombR12.Initial.Unconditional

/-! The unconditional estimate with the first visit fixed at zero
saves 97ψ after summing ordered labels. -/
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

theorem first_law (F : FlowData a T) (pp : 0 < ψ) (h : returnCondition W F.toDensity)
    (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    High F.extended (fun n y => ∀ i j, i ≠ j →
      (y i,y j) ∉ narrow F n ψ (inner F S n)) := by
  apply High.realBound (Decay.power (sq_nonneg F.extended.Cf) (show 0 < 97*ψ by positivity))
  filter_upwards [narrow_integrated F h S cp F.hc₀ pp pp,eventually_gt_atTop (0:ℕ)] with n g l
  have np : 0 < (n:ℝ) := by exact_mod_cast l
  have m := g _ (inner_compact F S n) (inner_bound F S n) (buf n)
  let bad (i j : Fin n) := {y : State n | (y i,y j) ∈ narrow F n ψ (inner F S n)}
  have f := union_cost F.extended (bad:=bad)
    (show 0 ≤ F.extended.Cf ^2 * (n:ℝ)^(-2-98*ψ+ψ) by positivity)
    (fun i j d => (by_volume F.extended d m.1).trans
      (mul_le_mul_of_nonneg_left m.2 (sq_nonneg _)))
  simp only [not_forall,exists_prop,not_not]
  refine f.trans_eq ?_
  rw [mul_left_comm,← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_add np]
  push_cast
  ring_nf

theorem too_close (np : 0 < N) (qp : 0 < Q) (rp : 0 < r)
    (f : 1 ≤ A*Real.log N)
    (u : N^(100*ψ) ≤ Q*((A*Real.log N)⁻¹*(N*r^2*Q^2)⁻¹)) :
    r ≤ wide N (-50*ψ) Q := by
  have b : 0 < A*Real.log N := zero_lt_one.trans_le f
  have g : N^(100*ψ) ≤ Q*(N*r^2*Q^2)⁻¹ := u.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ f)) qp.le)
  apply le_of_sq_le_sq _ (wide_pos np qp).le
  rw [wide_sq np qp,Real.rpow_add np,Real.rpow_neg_one,show 2*(-50*ψ) = -(100*ψ) by ring,
    Real.rpow_neg np.le]
  field_simp at g ⊢
  nlinarith only [g]

theorem slow_apart (np : 1 < N) (p : fineMark ψ) (rp : 0 < r)
    (u : 0 ≤ v) (s : FreePin.q N r v ≤ cutoff N ψ) :
    wide N (-50*ψ) (FreePin.q N r v) < r := by
  let Q := FreePin.q N r v
  have hn := zero_lt_one.trans np
  have qp : 0 < Q := (Real.rpow_pos_of_pos hn _).trans_le (Start.floor_scale np.le rp u)
  have e : Q = r + v + (Real.sqrt (N*r))⁻¹ :=
    min_eq_right ((min_lt_iff.mp (s.trans_lt (p.cut np))).resolve_left (lt_irrefl _)).le
  have v₀ : (N*r)⁻¹ ≤ Q^2 := by
    have m : (Real.sqrt (N*r))⁻¹ ≤ Q := by rw [e]; linarith
    simpa only [inv_pow,Real.sq_sqrt (mul_pos hn rp).le] using
      pow_le_pow_left₀ (by positivity) m 2
  have y : N * Q^3 < N^(100*ψ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp.le s 3) hn.le) ?_
    rw [cutoff,← Real.rpow_mul_natCast hn.le,mul_comm,← Real.rpow_add_one hn.ne']
    exact Real.rpow_lt_rpow_of_exponent_lt np (by push_cast;linarith [p.1])
  have b : wide N (-50*ψ) Q < (N*Q^2)⁻¹ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [wide_sq hn qp,Real.rpow_add hn,Real.rpow_neg_one,show 2*(-50*ψ) = -(100*ψ) by ring,
      Real.rpow_neg hn.le]
    field_simp
    nlinarith only [y]
  refine b.trans_le ?_
  field_simp at v₀ ⊢
  nlinarith only [v₀]
end
end CoulombR12.Initial
