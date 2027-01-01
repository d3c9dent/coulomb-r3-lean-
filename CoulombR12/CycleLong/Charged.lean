import CoulombR12.CycleLong.Price

/-! Integrated long-lag Hilbert–Schmidt bound with both launch restrictions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLong
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}

theorem charged (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W ν) (R : ℝ) (hd : 0 < d) (small : a ≤ d/4)
    (pd : 0 < D) (pb : 0 < B) (pe : 0 < η) (pk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ K ⊆ closedBall (0:PhasePoint) R, IsCompact K → Buffered S κ n K →
      Price F.toDensity K a d D B η n := by
  obtain ⟨R',rp,g⟩ := range F.toDensity R
  have wp : 0 < widen F.toDensity := by linarith [big F]
  filter_upwards [common_force h S rp (half_pos hd) (mul_pos wp pd).le (half_pos pe) pb pk,
    absorb_constant (factor (widen F.toDensity)) pe,eventually_gt_atTop 0]
    with n c pay np K sub m y H L p q r u z lp b pp l qp k up
  have pn : 0 < (n:ℝ) := by exact_mod_cast np
  have r₀ := (Real.rpow_pos_of_pos pn _).trans_le k
  have c₀ := c K m y H
  have e := k.trans (le_mul_of_one_le_left r₀.le (show 1 ≤ widen F.toDensity by linarith [big F]))
  have t := transport F (g H z K sub) m.measurableSet small pp qp r₀ up
  exact t.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (record_upper F H R' m pp l fun x y => c₀ x y _ e))).trans
      (divide (big F) lp pp qp r₀ up H.cost_nn b (Real.rpow_pos_of_pos pn _) pay))

lemma free (w : Price P K a d D B η n) (pp : 0 < p) (l : p ≤ D) (qp : 0 < q)
    (k : (n:ℝ)^(-B) ≤ r) (up : 0 < u) :
    (∫⁻ t in far a T d p q r u, energy K (orbit P 0) p q r u t) ≤
      ENNReal.ofReal ((n:ℝ)^η / (q*u)^3) := by
  have y := w 0 1 p q r u (by simp) le_rfl (by simp;exact (Real.rpow_nonneg (by positivity) _).trans k)
    pp l qp k up
  simpa using y

end
end CoulombR12.CycleLong
