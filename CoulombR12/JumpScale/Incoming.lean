import CoulombR12.JumpScale.Request

/-! A first marked spike gives the signed Kepler test against its incoming forecast. -/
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



theorem Request.incoming (mark : Marks.marked F.base A₁.ψ e)
    (fast : Marks.cutoff P.N A₁.ψ < e.initialScale)
    (ss : f.ss ≤ 1) (wide₀ : A₁.ψ ≤ ρ) :
    Report F S e s q h τ ρ (2*speedCost cal₀ w.β) := by
  have leg := req.window.toCenter.incoming ss
  obtain ⟨K,jr⟩ := CoreEstimate.journey req.window leg
  apply JumpReading.clue req.window jr leg.mid rfl (k:=false) _ rfl rfl
    req.pin_bound (velocity req.speed.2)
  · refine JumpReading.incoming jr req.ht (JumpReading.origin (req.start _))
      (JumpReading.origin (req.start _)) mark fast ?_ ?_
    · rw [←req.window.speed]
      exact compare req.nn req.qp req.speed.1 wide₀
    have c := allow req.fees.step req.nn req.qp req.qu req.speed.1 req.dp req.radius_le req.radius_le
    have a := Marks.wide_pos (d:=δ) P.hN f.hQ
    have b := Marks.wide_pos (d:=ρ) P.hN req.qp
    dsimp only at c
    linarith only [c,a,b]
  simp only [PinDensity.duration,Bool.false_eq_true,↓reduceIte,KeplerVolume.clock,
    max_eq_left req.ht.1,min_eq_right req.ht.2,sub_eq_add_neg]

end
end CoulombR12.JumpScale
