import CoulombR12.IntervalAnchor.AnchorHeight
import CoulombR12.AnchorFlight.Theorem

/-! Energy of the interacting anchor pair and the exact work identity for the time-dependent background. This does not assume a bound on its mutual acceleration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open CoulombR12.Tree (μ₀ μ₁)
open Restoration (R)
open scoped Interval
variable {B : IntervalBackground} {N s t C τ δ χ ν Q M : ℝ} {X : ℝ → Pair} {x : Pair}

def energy (N : ℝ) (x : Pair) :=
  (1/2:ℝ)*(‖x.1.2‖^2+‖x.2.2‖^2) + 1/(N*‖x.1.1-x.2.1‖)

theorem eq (N : ℝ) (x : Pair) : energy N x = hamiltonian N x := by
  unfold energy hamiltonian sep
  ring

lemma positive (np : 0 < N) (x : Pair) : 0 ≤ energy N x := by
  unfold energy
  positivity

lemma work_bound (np : 0 < N) (B : IntervalBackground) (t : ℝ) (x : Pair) :
    |workOnInterval B t x| ≤ 4*B.Emax*(1+energy N x) := by
  have h := slopeOnInterval np B t x
  have ht : 0 < height N x := Real.sqrt_pos.mpr (hpos np x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*height N x),
    div_le_iff₀ (by positivity)] at h
  have v : height N x ≤ 1+energy N x := by
    have q : height N x ^2 = 1+energy N x := (hsq np x).trans (by rw [eq])
    nlinarith [positive np x,sq_nonneg (height N x-1)]
  exact h.trans ((by ring : 2*B.Emax*(2*height N x) = 4*B.Emax*height N x).trans_le
    (mul_le_mul_of_nonneg_left v (by positivity [B.hEmax])))

theorem work (np : 0 < N) (d : DifferentialOnInterval B N X t) (ne : 0 < ‖sep (X t)‖) :
    HasDerivAt (fun r => energy N (X r))
      (inner ℝ (X t).1.2 (B.E t (X t).1.1) + inner ℝ (X t).2.2 (B.E t (X t).2.1)) t ∧
    |deriv (fun r => energy N (X r)) t| ≤ 4*B.Emax*(1+energy N (X t)) := by
  have k : HasDerivAt (fun r => energy N (X r)) (workOnInterval B t (X t)) t := by
    simp only [eq]
    exact energy_derivOnInterval d ne
  exact ⟨k,k.deriv.symm ▸ work_bound np B t (X t)⟩

end
end CoulombR12.AnchorDetails
