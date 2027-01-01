import CoulombR12.Route.Input

/-! Mass on the full signed interval, tail and both endpoint kicks with the actual Q, before any velocity or position exclusions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BranchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Returns
open scoped Interval
set_option synthInstance.maxSize 8192

open SimpleGraph Route

theorem both_signs {V : Type u} [Fintype V] [DecidableEq V] {a T C N : ℝ}
    {d : Frame V a T} (U : Frame.Pulses d C N) {i j : V} {e : RoughPin}
    (cp : 0 ≤ C) (w : roughChild d.G d.tree d.root U.H i j) (m : e ∈ U.valid j)
    (h : e.1 ∈ Icc (roughDelta N) (T-roughDelta N)) :
    let H := Jump.duration N
    (∫ t in Icc (-a) T, ‖U.F j e t‖) ≤ C ∧
    (∫ t in {t ∈ Icc (-a) T | H ≤ |t-e.1|}, ‖U.F j e t‖) ≤ C*H ∧
    U.Q j e / C ≤ ‖e.2.2 + (2:ℝ) • ∫ t in e.1..e.1+H, U.F j e t‖ ∧
    U.Q j e / C ≤ ‖e.2.2 + (2:ℝ) • ∫ t in e.1..e.1-H, U.F j e t‖ := by
  intro H
  obtain ⟨_,q,u⟩ := U.hard _ _ w _ m
  obtain ⟨r,s⟩ := U.kick _ _ w _ m h H (Or.inl rfl)
  have t := (U.kick _ _ w _ m h (-H) (Or.inr rfl)).2
  refine ⟨?_,r,s,?_⟩
  · exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (u.trans (mul_le_of_le_one_right cp q))
  rw [sub_eq_add_neg]
  exact t

end
end CoulombR12.BranchDetails
