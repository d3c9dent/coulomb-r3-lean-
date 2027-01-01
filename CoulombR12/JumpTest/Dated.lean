import CoulombR12.JumpTest.Center

/-! A retained relative phase, after undoing the negative-time shear, passes the density test. -/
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
open TreeVolume (pre)

include reg ev qp box sz hp top act z₀ fees ini in
theorem dated {Y : RoughPin} (mp : 0 ≤ M)
    (time : Y.1 ∈ Dates.band e M ∩ Dates.domain A₁ e)
    (raw : TreeVolume.Ranges P F.base A₁.A w.β e.left e.right (pin Y.1))
    (actual : (pre Y).2 = history P (pin Y.1) e.right-history P (pin Y.1) e.left) :
    Reading F cal₀ A₁ (cap cal₀ w) M τ ξ ρ (nearby F S n) n q h
      (history P (pin Y.1) e.left,Y) := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (reg.cert e (reg.marks e ev.mark))
  have t : pin Y.1 ∈ Icc 0 P.t₁ :=
    ⟨le_max_right ..,max_le time.2.2 reg.date.le⟩
  have a : Y.1 ∈ Icc (-A₁.Tbar) T :=
    ⟨(neg_le_neg (min_le_left ..)).trans time.2.1,time.2.2.trans reg.stop⟩
  have c := close (M:=M) m t ((Moments.band_pin m.speed time.1).trans
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+3) f.h_pos.le))
  obtain ⟨r,g⟩ := obtain_report reg sz ev act z₀ fees ini m qp hp box top t c raw
  rw [←reg.size]
  refine JumpReading.record r.window a (early reg sz ev qp box mp time)
    qp hp r.speed r.height r.cutoff (ev.big.trans_eq (height m).symm) actual ?_
  rw [actual]
  exact g

end
end CoulombR12.JumpTest
