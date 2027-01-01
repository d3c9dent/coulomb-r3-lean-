import CoulombR12.ElasticCost.Dates

/-! Integrate both date ranges and check the shell width against the speed and weight-layer bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticCost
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
open ElasticEnergy (Buffer)
open ElasticVolume (allowed covers)
variable {α ζ : ℝ} (bd : PlainPrice.Bounds F S w cal₀ A₁ M τ n)

variable (bnd : Bounds F S w cal₀ M τ α n)
    (op : ¬tagged J br j₁) (ord : j₁.val ∈ br.order.forest.edgeSet) (out : ¬paired br j₁)
    (qp : 0 < q) (hp : 0 < h)

def region (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings) (Λ : Finset ℝ)
    (d M τ q h α : ℝ) (n : ℕ) :=
  short F S w cal₀ A Λ d M τ q h n ∪ long F S w cal₀ A Λ d M τ q h α n

include bd bnd op ord out qp hp in
theorem price (L : Volume.Shell br) (v d : ℝ) (Λ : Finset ℝ) :
    (volume.prod (laws w cal₀ A₁ v L J j₁)) (region F S w cal₀ A₁ Λ d M τ q h α n) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ex α+9*τ)/q) := by
  have h₁ := early bd bnd op ord out qp hp L v d Λ
  have h₂ := late bd bnd op ord out qp hp L v d Λ
  refine ((measure_union_le _ _).trans (add_le_add h₁ h₂)).trans ?_
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←two_mul,←mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ qp.le
  refine (mul_le_mul_of_nonneg_right (by linarith [bd.fee.slow] : 2 ≤ (n:ℝ)^τ)
    (by positivity)).trans ?_
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith [bd.tp])

lemma narrow (nn : 1 ≤ N) (slow : 2 ≤ N^τ) (qp : 0 < q) (low : N^(-4*τ) ≤ 2*q)
    (small : 5*τ ≤ α) (slack : -1+2*ρ+5*τ ≤ -2*α) :
    wide N ρ q ≤ q ∧ wide N ρ q ≤ N^(-α) := by
  have np := zero_lt_one.trans_le nn
  have q₀ : N^(-5*τ) ≤ q := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np τ)
    rw [←Real.rpow_add np,show τ + -5*τ = -4*τ by ring]
    exact low.trans (mul_le_mul_of_nonneg_right slow qp.le)
  suffices y : wide N ρ q ≤ N^(-α) from
    ⟨y.trans ((Real.rpow_le_rpow_of_exponent_le nn (by linarith : -α ≤ -5*τ)).trans q₀),y⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [Initial.wide_sq np qp,div_le_iff₀ qp,←Real.rpow_mul_natCast np.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q₀ (by positivity))
  rw [←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  push_cast;linarith

end
end CoulombR12.ElasticCost
