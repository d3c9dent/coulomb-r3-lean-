import CoulombR12.PlainJump.Request

/-! A genuine secondary visit gives a signed flight event with both launch preimages in the enlargement. -/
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

variable (req : Request F S w cal₀ A₁ f C₇ s τ δ ρ q h)
include req

lemma Request.location (side : (i = e.left ∧ j = e.right) ∨ (i = e.right ∧ j = e.left))
    (l : ‖history P s i-z‖ ≤ CoreEstimate.price e cal₀ C₇ (amount F.base w.β P.N δ q)) :
    JumpReading.lift F s z ∈ nearby F S τ n := by
  have a := ForceGap.compare req.window.actual req.controls req.cheap req.pos one_pos
    le_rfl (by rw [one_mul];exact req.paid) side req.window.date
  have b := fee req.fees req.controls req.paid req.qp req.qu req.dp
    (by linarith [req.tp,req.radius_le] : δ ≤ ρ) req.small
  exact entry req.ht (req.start i) a l (b.trans_eq (by rw [req.num]))

theorem Request.secondary (vp : 0 ≤ ν) (second : P.N^(-2*ν) ≤ f.ss)
    (wide₀ : ν+τ ≤ ρ) :
    Report F S e s q h τ ρ (2*speedCost cal₀ w.β) := by
  obtain ⟨k,t,leg,far,small⟩ :=
    JumpArc.secondary_arc req.window.toCenter req.window.actual.stop req.nn vp second
  obtain ⟨K,jr⟩ := CoreEstimate.journey req.window leg
  refine JumpReading.clue req.window jr leg.mid rfl (k:=k) rfl rfl rfl
    req.pin_bound (JumpScale.velocity req.speed.2) ?_
  rw [req.window.cell] at far
  refine JumpReading.actual jr req.ht ⟨leg.last.1,leg.last.2.trans req.window.actual.stop⟩ far
    (req.location (Or.inl ⟨rfl,rfl⟩) jr.left_at)
    (req.location (Or.inr ⟨rfl,rfl⟩) jr.right_at)
    (Marks.wide_pos P.hN req.qp).le ?_
  exact (add_le_add (add_le_add le_rfl small) le_rfl).trans
    (JumpScale.allow req.fees.step req.nn req.qp req.qu req.speed.1 req.dp req.radius_le wide₀)

end
end CoulombR12.PlainJump
