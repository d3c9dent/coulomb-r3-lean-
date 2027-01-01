import CoulombR12.JumpScale.Incoming
import CoulombR12.JumpScale.Second
import CoulombR12.CrudeMark.Reduce

/-! Common high-peak and external weight conditions for the two marked alarms. -/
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

def center (cal : Calibration B) (M : ℝ) := cal.C*(4+M)

def cap (cal : Calibration B) (w : Coordinates.Range) := 2*speedCost cal w.β

lemma cap_one (cal : Calibration B) (w : Coordinates.Range) : 1 ≤ cap cal w := by
  unfold cap speedCost
  linarith [sq_nonneg (CoreEstimate.range B w.β * cal.Cq)]

structure Scale (A₁ : Graph.Settings) (τ ξ μ ρ : ℝ) : Prop where
  tp : 0 < τ
  peak : 5*τ ≤ ξ
  mp : 0 ≤ μ
  high : μ ≤ 100*A₁.ψ
  tiny : ForceGap.price A₁ τ ≤ 1/12
  rp : μ/2+2*τ ≤ ρ
  ru : ρ ≤ 1/12

structure Event (B : VlasovBackground) (A₁ : Graph.Settings)
    (τ ξ μ ρ : ℝ) (e : LocalEdge P) : Prop where
  mark : Marks.marked B A₁.ψ e
  big : P.N^ξ ≤ primary e
  low : Marks.low e B.T A₁.Tbar A₁.A μ
  proof : (Marks.cutoff P.N A₁.ψ < e.initialScale ∧
    secondary e (cell B.T B.L0) ≤ 1 ∧ A₁.ψ ≤ ρ) ∨
    ∃ ν : ℝ, 0 ≤ ν ∧ P.N^(-2*ν) ≤ secondary e (cell B.T B.L0) ∧ ν+τ ≤ ρ

lemma height (m : Match cal f) : f.Dscale = primary e := by
  rw [f.peak_eq,m.speed];rfl

lemma nextPeak (m : Match cal f) : f.ss = secondary e (cell B.T B.L0) := by
  rw [Profile.ss,m.cell,m.speed];rfl

lemma Scale.pos (u : Scale A₁ τ ξ μ ρ) : 0 ≤ ρ := by linarith [u.tp,u.mp,u.rp]

end
end CoulombR12.JumpTest
