import CoulombR12.InitialMarks.Branch

/-! An unconditional first mark costs a constant times N^(-2+60ψ). The second-hit term is smaller. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

def firstFee (F : FlowData a T) := toll F.extended + F.extended.Cf^2

lemma first_nn (F : FlowData a T) : 0 ≤ firstFee F :=
  add_nonneg (toll_nonneg _) (sq_nonneg _)

theorem first (F : FlowData a T) (p : fineMark ψ)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, J ⊆ inner F S n →
      ((law F.extended).prod (law F.extended)).real (ticket F n ψ J) ≤
        firstFee F * (n:ℝ)^(-2+60*ψ) := by
  filter_upwards [integrated F h S cp F.hc₀ p.1 p.1,eventually_gt_atTop (1:ℕ)]
    with n v l J g
  have q := v _ (inner_compact F S n) (inner_bound F S n) (buf n)
  have nm : 1 < (n:ℝ) := by exact_mod_cast l
  have sub : ticket F n ψ J ⊆ slow n (cutoff n ψ) ∪ forecast F n ψ (inner F S n) :=
    fun _ t => or_iff_not_imp_left.mpr fun a =>
      ⟨g t.1,g t.2.1,lt_of_not_ge a,t.2.2⟩
  rw [firstFee,add_mul]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (slow_real F.extended nm p) ?_))
  exact (pair_real F.extended (forecast_meas F n ψ (inner_compact F S n).measurableSet) q.1).trans
    (mul_le_mul_of_nonneg_left (q.2.trans (Real.rpow_le_rpow_of_exponent_le nm.le
      (by linarith [p.1]))) (sq_nonneg _))

end
end CoulombR12.InitialMarks
