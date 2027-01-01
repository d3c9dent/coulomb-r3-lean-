import CoulombR12.JumpTest.Report

/-! The original central band controls even a clipped measurement time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open Returns (Weights Threshold)
open PinDensity (nearby scaleP Reading)
open JumpScale (Report Fees Request)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}

variable (reg : Dates.Ready cal₀ A₁ w.p Λ d M P)
    (sz : Scale A₁ τ ξ μ ρ) (ev : Event F.base A₁ τ ξ μ ρ e)
    (act : Actual F.base P) (z₀ : ForceGap.Control F.base w A₁ τ P)
    (fees : Fees F w cal₀ (center cal₀ M) τ n)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (m : Match cal₀ f)
    (qp : 0 < q) (hp : 0 < h) (box : e.initialScale ∈ Icc q (2*q))
    (top : primary e ∈ Icc h (2*h)) (hs : s ∈ Icc 0 P.t₁)
    (min₀ : P.r e.left e.right s ≤ center cal₀ M*f.p)
    (ran : TreeVolume.Ranges P F.base A₁.A w.β e.left e.right s)

open PinMoment (pin)

lemma close (m : Match cal₀ f)
    (hs : s ∈ Icc 0 P.t₁) (gap : |s-f.tau| ≤ (M+3)*f.h) :
    P.r e.left e.right s ≤ center cal₀ M*f.p := by
  have l : f.Q*|s-f.tau| ≤ (M+3)*f.p :=
    (mul_le_mul_of_nonneg_left gap f.hQ.le).trans_eq (by
      unfold Profile.h
      rw [mul_left_comm,mul_div_cancel₀ _ f.hQ.ne'])
  refine (f.spread _ f.htau _ hs).trans ?_
  rw [m.upper,center,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cal₀.Cp.le
  change f.p + _ ≤ _
  linarith only [l]

include reg ev qp box sz in
lemma early (mp : 0 ≤ M) (time : t ∈ Dates.band e M ∩ Dates.domain A₁ e) :
    -(M*Marks.wide P.N ρ q/q) ≤ t := by
  have b := reg.cert e (reg.marks e ev.mark)
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  have h := Measured.in_band b ((Real.one_le_rpow nn (by linarith [sz.tp,sz.peak])).trans ev.big)
    qp box.1 mp time.1 time.2.2
  exact le_trans (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (Marks.radius_pos P.hN qp).le (Real.one_le_rpow nn sz.pos))
    mp) qp.le)) h.1

end
end CoulombR12.JumpTest
