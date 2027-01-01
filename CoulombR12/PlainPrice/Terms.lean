import CoulombR12.PlainJump.Event

/-! Uniform estimates for ordinary tree pins and the two ways of paying for a central sample. -/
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

structure Bounds (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A₁ : Graph.Settings)
    (M τ : ℝ) (n : ℕ) : Prop where
  nn : 3 ≤ (n:ℝ)
  tp : 0 < τ
  fl : 1 ≤ A₁.A * Real.log n
  fee : Fees F w cal₀ (center cal₀ M) τ n
  light : PinDensity.Light w cal₀ A₁ τ n
  cost : OrdinaryCost.cost (spanR F.base w.β) (PlainJump.size cal₀ w M) (T+A₁.Tbar) ≤ (n:ℝ)^τ
  room : OrdinaryCost.Capacity F (nearby F S τ n) A₁.Tbar (cap cal₀ w) M τ n
  conv : PairStage.Log cal₀ A₁ n τ

theorem bounds (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A₁ : Graph.Settings)
    (hw : Returns.returnCondition W₀ F.toDensity) (mp : 0 ≤ M) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Bounds F S w cal A₁ M τ n := by
  filter_upwards [eventually_ge_atTop (3:ℕ),OrdinaryCost.factor A₁,
    tendsto_natCast_atTop_atTop.eventually (JumpScale.fees F w cal (center cal M) tp),
    tendsto_natCast_atTop_atTop.eventually (PinDensity.light w cal A₁ tp),
    OrdinaryCost.modest (spanR F.base w.β) (PlainJump.size cal w M) (T+A₁.Tbar) tp,
    OrdinaryCost.capacity F S hw A₁.tp.le (JumpTest.cap_one cal w) mp tp,
    PairStage.logs cal A₁ tp]
    with n nn fl fee l c r p
  exact ⟨by exact_mod_cast nn,tp,fl,fee,l,c,r,p⟩

def Good (A₁ : Graph.Settings) (T τ μ ρ q : ℝ) (e : LocalEdge P) :=
  q ≤ wide P.N (ρ+2*τ) q ∨
    μ ≤ ceiling τ ∧ Marks.weight e T A₁.Tbar A₁.A ≤ P.N^(ceiling τ)

lemma ratio (np : 0 < N) (qu : q ≤ 1) (tp : 0 < τ)
    (h : wide N (ρ+2*τ) q < q) (nn : 1 ≤ N) (qp : 0 < q) :
    wide N ρ q ≤ q ∧ wide N ρ q ≤ N^(-2*τ) := by
  refine ⟨(JumpScale.compare nn qp le_rfl (by linarith : ρ ≤ ρ+2*τ)).trans h.le,?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np (2*τ))
  rw [←Real.rpow_add np,show -2*τ+2*τ = 0 by ring,Real.rpow_zero,wide,mul_assoc,←Real.rpow_add np]
  exact h.le.trans qu

end
end CoulombR12.PlainPrice
