import CoulombR12.PlainPrice.Band

/-! The physical inverse weight cancels the speed denominator. Reserve two powers of the small exponent for the dyadic sum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainPrice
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
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}
open PlainJump (Frame Event ceiling)
open TreeVolume (spanR Ed)
open Volume (laws tagged paired)
open Coordinates.Range (Branch)
open FirstEquality (power power_le power_plus)
variable {H₁ : Full n} {br : Branch H₁} {L₁ : Volume.Shell br} {j₁ : Ed br}
    {J : Set (Sym2 (Fin n))} {Y : Set (PhasePoint × RoughPin)} {θ : ℝ}

def floor (N q ξ τ : ℝ) := N^(ξ-2*τ)/q

lemma floor_pos (np : 0 < N) (qp : 0 < q) : 0 < floor N q ξ τ := by
  unfold floor; positivity

def bill (n : ℕ) (q ξ τ δ : ℝ) := ENNReal.ofReal (floor n q ξ τ)⁻¹ * power n (-δ)

lemma price (nn : 1 ≤ (n:ℝ)) (qp : 0 < q)
    (margin : 2*ρ+13*τ+10*θ ≤ ξ+δ) :
    bill n q ξ τ δ * ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+9*τ)/q) ≤
      power n (-(2*τ)) * power n (-1-10*θ) := by
  have np := zero_lt_one.trans_le nn
  rw [bill,←power_plus np,power,power,floor,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_div,mul_right_comm,div_mul_div_comm,mul_comm q, mul_div_mul_right _ _ qp.ne',
    ←Real.rpow_sub np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  linarith

lemma below (reg : Dates.Ready cal₀ A₁ w.p Λ d M P) (log : PairStage.Log cal₀ A₁ n τ)
    (iso : Isolated F.base e A₁.ε) (hi : e.initialScale ≤ 2*q)
    (qp : 0 < q) (big : P.N^ξ ≤ primary e) (slack : 2 ≤ (n:ℝ)^τ) :
    floor n q ξ τ ≤ Marks.weight e T A₁.Tbar A₁.A := by
  have z := big.trans (PairStage.conversion reg log iso)
  have p := P.hN
  rw [reg.size] at z p
  refine (div_le_iff₀ qp).mpr ?_
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p (2*τ))
  rw [←Real.rpow_add p,add_sub_cancel, two_mul, Real.rpow_add p]
  refine z.trans ?_
  have g := hi.trans (mul_le_mul_of_nonneg_right slack qp.le)
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g
    (Real.rpow_pos_of_pos p τ).le)
    (show 0 ≤ Marks.weight e T A₁.Tbar A₁.A from measureReal_nonneg)
  convert m using 1; ring

end
end CoulombR12.PlainPrice
