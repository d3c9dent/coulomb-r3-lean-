import CoulombR12.Returns.Selected
import CoulombR12.ElasticEnergy.Event

/-! Simultaneous limits for the central time strip and the positive-time scattering estimate. -/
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

def limits (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (α : ℝ) (n : ℕ) :=
  allowed F S (ElasticEnergy.bound F.base w.β cal₀) (Initial.lag F) ((n:ℝ)^(-α)) n

structure Bounds (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (M τ α : ℝ) (n : ℕ) : Prop where
  ap : 0 < α
  mp : 0 ≤ M
  lim : τ+4*α ≤ 1/2
  buf : Buffer F S ((n:ℝ)^(-α)) n
  c : 16/slope cal₀.c (center cal₀ M) ≤ (n:ℝ)^τ
  cost : OrdinaryCost.cost (spanR F.base w.β) (PlainJump.size cal₀ w M) (1+M) ≤ (n:ℝ)^τ
  mass : volume (limits F S w cal₀ α n) ≤ ENNReal.ofReal ((n:ℝ)^(-α/3))

theorem bounds (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (hw : Returns.Admissible W₀ F.toDensity)
    (mp : 0 ≤ M) (tp : 0 < τ) (ap : 0 < α) (lim : τ+4*α ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, Bounds F S w cal₀ M τ α n := by
  filter_upwards [ElasticEnergy.buffer F S ap, ((tendsto_rpow_atTop tp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (16/slope cal₀.c (center cal₀ M))),
    OrdinaryCost.modest (spanR F.base w.β) (PlainJump.size cal₀ w M) (1+M) tp,
    ElasticVolume.allowed_vol hw S (ElasticEnergy.positive F.base w.β cal₀)
      (Initial.lag_pos F) ap] with n i c u v
  exact ⟨ap,mp,lim,i,c,u,v⟩

end
end CoulombR12.ElasticCost
