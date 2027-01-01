import CoulombR12.MixedDetails.Incoming

/-! Apply the exact logarithmic estimate at once to all physical profiles with the manuscript's effective-number lower bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

open Passages.Marks

theorem incoming_edge {ψ : ℝ} (hψ : 0 < ψ) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {k : ℕ} {P : GroupSystem k} {i j : Fin k}
      (F : Profile P i j), P.N = N → P.t₁ ≤ 1 → pulseTheta P.N F.p F.Q ≤ M →
      N^(3*ψ) ≤ effective N F.Q → F.ss ≤ 1 →
      weighted (rate P i j) F.tau ≤
        (2/F.c^2 + F.K₂) * Passages.radius P.N F.Q := by
  filter_upwards [eventually_ge_atTop (1:ℝ),logarithm hψ (Real.log (1+M))]
    with n hn hd k P i j F eq o cap g sm
  subst n
  have np := P.hN
  have qp := F.hQ
  have cp := F.hc
  have a := Repeat.width_log hn F.p_pos qp F.hQ1 F.law.time o cap
  have b := (primary np qp (a.trans (hd F.Q g)) sm).1
  have w := incoming_log F o
  rw [add_mul]
  refine w.trans (add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) ?_)
  exact mul_le_of_le_one_right (mul_nonneg F.pos₂.le
    (by unfold Passages.radius; positivity)) (Real.sqrt_le_one.mpr sm)

end
end CoulombR12.MixedDetails
