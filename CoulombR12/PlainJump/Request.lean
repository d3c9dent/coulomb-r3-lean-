import CoulombR12.PlainJump.Fee

/-! Launch preimages remain in an enlargement of the occupied set of polynomially shrinking radius. -/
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

open JumpReading (Clue lift)
variable {R₁ R₂ : ℝ}
lemma entry (hs : s ∈ Icc 0 T) (ini : history P 0 i ∈ Initial.inner F S n)
    (first : ‖history P s i - F.toDensity.move 0 s (history P 0 i)‖ ≤ R₁)
    (second : ‖history P s i - z‖ ≤ R₂)
    (fit : growth F.toDensity*(R₁+R₂) ≤ (n:ℝ)^(-τ)) :
    lift F s z ∈ nearby F S τ n := by
  have e : dist z (F.toDensity.move 0 s (history P 0 i)) ≤ R₁+R₂ := by
    rw [dist_eq_norm,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (by rw [norm_sub_rev];exact second) first)
  refine ⟨_,ini,?_⟩
  have j := (F.toDensity.move_lipschitz hs F.origin).dist_le_mul z
    (F.toDensity.move 0 s (history P 0 i))
  rw [F.toDensity.inverse_move F.origin hs] at j
  exact j.trans ((mul_le_mul_of_nonneg_left e (Returns.growth_pos _).le).trans fit)
def Report (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (e : LocalEdge P) (s q h τ ρ C : ℝ) :=
  Clue F (nearby F S τ n) s P.N q (scaleP P.N q h * P.N^τ)
    (wide P.N ρ q) C (history P s e.left) (history P s e.right-history P s e.left)

structure Request (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A₁ : Graph.Settings)
    (f : Profile P e.left e.right) (C₇ s τ δ ρ q h : ℝ) : Prop where
  window : Input cal₀ f w.β C₇ s (radius P.N q/q) (amount F.base w.β P.N δ q)
  fees : Fees F w cal₀ C₇ τ P.N
  num : P.N = n
  controls : ForceGap.Control F.base w A₁ τ P
  cheap : Marks.low e T A₁.Tbar A₁.A (ceiling τ)
  paid : Marks.weight e T A₁.Tbar A₁.A ≤ P.N^(ceiling τ)
  start : ∀ i, history P 0 i ∈ Initial.inner F S n
  qp : 0 < q
  hp : 0 < h
  speed : f.Q ∈ Icc q (2*q)
  height : f.Dscale ∈ Icc h (2*h)
  cutoff : P.N^(-(1/3:ℝ)) ≤ f.Q
  dp : 0 ≤ δ
  pos : 0 ≤ ceiling τ
  small : wide P.N ρ q ≤ P.N^(-2*τ)
  tp : 0 < τ
  radius_le : δ+τ ≤ ρ

variable (req : Request F S w cal₀ A₁ f C₇ s τ δ ρ q h)
include req

lemma Request.nn : 1 ≤ P.N := by linarith [req.fees.size]
lemma Request.qu : q ≤ 1 := req.speed.1.trans f.hQ1
lemma Request.ht : s ∈ Icc 0 T :=
  ⟨req.window.date.1,req.window.date.2.trans req.window.actual.stop⟩

lemma Request.pin_bound :
    heightCost cal₀ C₇ * Real.log P.N * f.p ≤ scaleP P.N q h * P.N^τ := by
  apply JumpScale.pin req.fees.log
  rw [f.relations.1]
  exact (JumpReading.dyadic P.hN req.qp req.hp req.speed req.height).2

end
end CoulombR12.PlainJump
