import CoulombR12.PlainJump.Input

/-! Control both the flight error and the velocity correction using the full weight below a moving cutoff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainJump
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

def ceiling (τ : ℝ) := 1-6*τ

lemma units (np : 0 < N) :
    wide N (ceiling τ/2+τ) 1 = N^(-2*τ) := by
  apply (sq_eq_sq₀ (Marks.wide_pos np one_pos).le (Real.rpow_pos_of_pos np _).le).mp
  rw [Initial.wide_sq np one_pos,div_one,←Real.rpow_mul_natCast np.le]
  unfold ceiling
  congr 1
  push_cast
  ring

lemma fee (hu : Fees F w cal₀ C₇ τ P.N)
    (fees₀ : ForceGap.Control F.base w A₁ τ P)
    (pay : Marks.weight e T A₁.Tbar A₁.A ≤ P.N^(ceiling τ))
    (qp : 0 < q) (qu : q ≤ 1) (dp : 0 ≤ δ) (r : δ ≤ ρ)
    (tight : wide P.N ρ q ≤ P.N^(-2*τ)) :
    growth F.toDensity * (ForceGap.flight F.base w * wide P.N (ceiling τ/2+τ) 1 +
      price e cal₀ C₇ (amount F.base w.β P.N δ q)) ≤ P.N^(-τ) := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [hu.size]
  have k := Marks.const_pos F.base w.β
  have a₀ := Marks.radius_pos np qp
  have l := (JumpScale.scale (β:=w.β) (B:=F.base) nn qp qu dp r).trans
    (mul_le_mul_of_nonneg_left tight (by positivity))
  have d := mul_le_mul (show debit cal₀ C₇+2 ≤ |debit cal₀ C₇|+2 from
    add_le_add_left (le_abs_self _) _) l (by unfold amount Marks.raw;positivity) (by positivity)
  have a := fees₀.direct e 1 (ceiling τ) one_pos (by rwa [one_mul])
  have b := mul_le_mul_of_nonneg_right hu.cost₀ (Real.rpow_pos_of_pos np (-2*τ)).le
  rw [units np] at a ⊢
  rw [←Real.rpow_add np,show τ + -2*τ = -τ by ring,JumpScale.factor,mul_assoc] at b
  refine le_trans ?_ b
  apply mul_le_mul_of_nonneg_left _ (Returns.growth_pos _).le
  rw [CoreEstimate.price]
  linarith only [a,d]

end
end CoulombR12.PlainJump
