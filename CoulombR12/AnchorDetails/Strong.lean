import CoulombR12.AnchorDetails.Low

/-! Uniform divergence relative to B₁ for every prescribed constant, with the logarithm absorbed only after applying the integrated-weight estimate. -/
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

open Passages (Profile)
open Passages.Angles (Calibration)
open Coordinates PinMoment
open AnchorFlight
variable {n : ℕ} {P : GroupSystem n} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right} {μ ψ A Z : ℝ}

theorem offstrong (a : Sizes χ δ μ) (cal : Calibration B.toVlasovBackground)
    (ap : 0 < A) (zn : 0 ≤ Z) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {e : LocalEdge P}
      {F : Profile P e.left e.right} {M s : ℝ}, P.N = (n:ℝ) → Peak cal e F M δ s →
      F.p ≤ Z → P.N^μ ≤ bulkWeight P B.T A e.left e.right →
      C*R (2*χ) P.N < R 0 P.N * Real.sqrt (F.Wscale/P.N^δ) ∧
      ∀ t ∈ Icc 0 P.t₁, F.Dscale ≤ 1 ∨ F.lag ≤ |t-F.tau| →
        C*R (2*χ) P.N < P.r e.left e.right t := by
  filter_upwards [a.absolute C,a.payment cal ap zn,eventually_ge_atTop (3:ℕ)] with
    n hi pay nn P e F M s size h bd big
  rw [←size] at hi pay
  have nn' : 3 ≤ P.N := by rw [size]; exact_mod_cast nn
  have w := h.strong ap nn' bd pay big
  have v : C*R (2*χ) P.N < R 0 P.N * Real.sqrt (F.Wscale/P.N^δ) := by
    have g := hi.trans_le w
    rw [←square F δ] at g
    exact lt_of_pow_lt_pow_left₀ 2
      (mul_nonneg (Restoration.Rp 0 P.hN).le (Real.sqrt_nonneg _)) (lt_of_mul_lt_mul_left
      (lt_of_mul_lt_mul_right g (Real.rpow_nonneg P.hN.le _)) P.hN.le)
  refine ⟨v,fun t ht far => v.trans_le ?_⟩
  rw [←radius]
  exact off h a.dn (by linarith only [nn']) ht far

end
end CoulombR12.AnchorDetails
