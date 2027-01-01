import CoulombR12.InitialMarks.Conditional

/-! The marked leaf bound is valid at every parent, with zero contribution outside the chosen set. -/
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

def row (F : FlowData a T) (N ψ : ℝ) :=
  toll F.extended * (cutoff N ψ)^6 + forecastFee F * Real.log N * scale N ψ

def edge (F : FlowData a T) (N ψ : ℝ) (J : Set PhasePoint) (z : PhasePoint) :=
  {w | (w,z) ∈ ticket F N ψ J}

lemma row_nn (F : FlowData a T) (hn : 1 ≤ N) (ψ : ℝ) :
    0 ≤ row F N ψ :=
  add_nonneg (mul_nonneg (toll_nonneg _) (by positivity))
    (mul_nonneg (mul_nonneg (forecast_nn _) (Real.log_nonneg hn))
      (scale_pos (zero_lt_one.trans_le hn) _).le)

theorem rows (F : FlowData a T) (p : fineMark ψ) (S : Threshold W (law F.extended))
    (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, Region F S c n J → ∀ z,
      (law F.extended).real (edge F n ψ J z) ≤ row F n ψ := by
  filter_upwards [conditional F p,eventually_gt_atTop (1:ℕ)] with n h hn J reg z
  have l : 1 < (n:ℝ) := by exact_mod_cast hn
  by_cases hj : z ∈ J
  · have sub : edge F n ψ J z ⊆
        Prod.mk z ⁻¹' slow n (cutoff n ψ) ∪ far F n ψ (inner F S n) z := by
      rintro w ⟨a,b,d⟩
      rcases le_or_gt (Passages.Marks.speed n w z) (cutoff n ψ) with v|v
      · exact .inl ((flip_speed n z w).trans_le v)
      exact .inr ⟨reg.sub a,reg.sub b,v,d⟩
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · exact slow_bound F.extended z (cutoff_pos (zero_lt_one.trans l) ψ).le (p.cut l)
    exact h (inner_bound F S n) (inner_compact F S n).measurableSet (reg.good z hj)
  have e : edge F n ψ J z = ∅ := eq_empty_of_forall_notMem (fun _ m => hj m.2.1)
  rw [e,measureReal_empty]
  exact row_nn F l.le ψ

end
end CoulombR12.InitialMarks
