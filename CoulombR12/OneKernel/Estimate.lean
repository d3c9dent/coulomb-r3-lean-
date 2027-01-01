import CoulombR12.OneKernel.Cost
import CoulombR12.OneKernel.Powers
import CoulombR12.OneKernel.Physical

/-! Uniform N^(1+98μ) bound for the retained time integral. No choice of history as a function of time is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

def budget (a b C D E : ℝ) :=
  max (512*(b-a)) (64*Fork.dwell (D+E)*C)

/-- The projected set S need not have a common history or even be measurable. -/
theorem estimate (m : 130*μ < 1) :
    ∀ᶠ N : ℝ in atTop, ∀ {a b C D E p q : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ},
    a ≤ b → 0 ≤ C → Track a b D X → Track a b E Y →
    N^(-32*μ) ≤ q → q ≤ 8 →
    (∀ t ∈ S, t ∈ Icc a b ∧ ‖(X t).1-(Y t).1‖ ≤ C*p ∧ Admits N μ p q t ((X t).2-(Y t).2)) →
    mass S p q ≤ ENNReal.ofReal (budget a b C D E*N^(1+98*μ)) := by
  filter_upwards [uniform m (by norm_num : (0:ℝ) < 1/8),eventually_ge_atTop (1:ℝ)] with N pot n
  intro a b C D E p q X Y S ab cn h k s qu j
  have np := zero_lt_one.trans_le n
  have qp := (Real.rpow_pos_of_pos np _).trans_le s
  rcases S.eq_empty_or_nonempty with rfl | ⟨t,mt⟩
  · simp [mass]
  obtain ⟨z,l,u,_⟩ := (j t mt).2.2
  have pm := l.trans u
  have pp := (Real.rpow_pos_of_pos np _).trans_le pm
  rcases le_or_gt (q/8) p with w|w
  · refine (thick ab (fun t ht => (j t ht).1) qp w).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left ..) (fourth n s (by linarith))
      (by positivity) ((by have := sub_nonneg.mpr ab; positivity : 0 ≤ 512*(b-a)).trans
        (le_max_left ..))
  have f (t : ℝ) (ht : t ∈ S) := speed (j t ht).2.2 pot s w
  refine (thin h k cn pp qp qu (fun t ht =>
    ⟨(j t ht).1,(j t ht).2.1,f t ht⟩)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul (le_max_right ..) (inverse n pm s) (by positivity)
    ((by have := sub_nonneg.mpr ab; positivity : 0 ≤ 512*(b-a)).trans (le_max_left ..))

end
end CoulombR12.OneKernel
