import CoulombR12.JumpScale.Request

/-! Both corrected phases have admissible initial data. -/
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
open Returns (Weights Threshold)
open PinDensity (nearby scaleP)
open JumpReading (Clue)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

variable (req : Request F S w cal₀ A₁ f C₇ s τ δ ρ q h)
include req



lemma Request.location (side : (i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left))
    (l : ‖history P s i-z‖ ≤ CoreEstimate.price e cal₀ C₇ (amount F.base w.β P.N δ q)) :
    JumpReading.lift F s z ∈ nearby F S n := by
  have pay := req.paid
  rw [←req.window.speed] at pay
  have bill := (mul_le_mul_of_nonneg_right req.speed.1 measureReal_nonneg).trans pay
  have a := ForceGap.compare req.window.actual req.controls req.cheap
    (by positivity [A₁.pp]) req.qp req.qu bill side req.window.date
  have b := fee req.fees req.controls bill req.qp req.qu req.dp req.du
    (req.cutoff.trans req.speed.2) req.tiny
  exact JumpReading.entry req.ht (req.start i) a l (b.trans_eq (by rw [req.num]))

end
end CoulombR12.JumpScale
