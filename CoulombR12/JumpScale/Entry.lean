import CoulombR12.JumpScale.Fees

/-! Corrected initial preimages stay inside the occupied neighbourhood. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpScale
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

open Returns (growth)
variable {cal₀ : Calibration F.base}

variable (hu : Fees F w cal₀ C₇ τ P.N)
    (fees₀ : ForceGap.Control F.base w A₁ τ P)
    (pay : q * Marks.weight e T A₁.Tbar A₁.A ≤ P.N^(100*A₁.ψ))
    (qp : 0 < q) (qu : q ≤ 1) (dp : 0 ≤ δ) (du : δ ≤ 100*A₁.ψ/2+τ)
    (lo : P.N^(-(1/3:ℝ)) ≤ 2*q) (tiny : ForceGap.price A₁ τ ≤ 1/12)

include hu fees₀ pay qp qu dp du lo tiny in
lemma fee :
    growth F.toDensity * (ForceGap.flight F.base w * wide P.N (100*A₁.ψ/2+τ) q +
      price e cal₀ C₇ (amount F.base w.β P.N δ q)) ≤ P.N^(-(1/5:ℝ)) := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [hu.size]
  have l := scale (β:=w.β) (B:=F.base) nn qp qu dp du
  have k := Marks.const_pos F.base w.β
  have r := Marks.radius_pos np qp
  have d := mul_le_mul (show debit cal₀ C₇+2 ≤ |debit cal₀ C₇|+2 from
    add_le_add_left (le_abs_self _) _) l (by unfold amount Marks.raw;positivity) (by positivity)
  have a := fees₀.direct e q _ qp pay
  have b := mul_le_mul_of_nonneg_right hu.cost₀
    (Marks.wide_pos (d:=100*A₁.ψ/2+τ) np qp).le
  have c : P.N^τ * wide P.N (100*A₁.ψ/2+τ) q = wide P.N (ForceGap.price A₁ τ) q := by
    rw [wide,wide,mul_left_comm,←Real.rpow_add np,ForceGap.price]
    congr 2
    ring
  rw [c,factor,mul_assoc] at b
  refine le_trans ?_ (b.trans ((CrudeMark.upper tiny nn qp lo).trans ?_))
  · apply mul_le_mul_of_nonneg_left _ (Returns.growth_pos _).le
    rw [CoreEstimate.price]
    linarith only [a,d]
  exact (mul_le_mul_of_nonneg_right hu.cheap (by positivity : 0 ≤ P.N^(-(1/4:ℝ)))).trans_eq
    (by rw [←Real.rpow_add np];norm_num)

end
end CoulombR12.JumpScale
