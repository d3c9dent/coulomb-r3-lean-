import CoulombR12.FixedForce.Funds

/-! Quantitative prescribed force on a fast isolated unmarked pair, with a uniform selector. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FixedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)

open CoreForce (width width_pos growth bill tail)
open Marks (raw wide)
open Prescribed (Recipe)
open JumpScale (amount)
open JumpTest (center)
variable {β τ ξ ρ η χ μ : ℝ} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {d : ℝ} {cal₀ : Calibration F.base}
    {W₀ : Returns.Weights} {S : Returns.Threshold W₀ (Initial.law F.extended)}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable (nn : 1 ≤ N) (xp : 0 ≤ ξ) (tp : 0 < τ) (low : N^(-ξ) ≤ Q)

abbrev Law (T N δ τ : ℝ) :=
  Recipe T N (CoreForce.width N) (raw N (δ/2+5*τ)) (raw N 0)

lemma law (t : 0 ≤ T) (np : 0 < N) (δ τ : ℝ) : Nonempty (Law T N δ τ) :=
  Prescribed.exists_recipe t (pos np _).le (pos np _) _ _

structure Regime (τ ξ δ : ℝ) : Prop where
  tp : 0 < τ
  coarse : 10*τ ≤ ξ
  small : ξ ≤ 1/10
  lower : 5*ξ ≤ δ

variable (env : Regime τ ξ δ)

include env in
lemma Regime.nonneg : 0 ≤ ξ := by linarith [env.tp,env.coarse]

include env in
lemma Regime.dp : 0 ≤ δ := by linarith [env.nonneg,env.lower]

include env in
lemma cost (rec₀ : Law T N δ τ) (b₁ : Funds cal C₇ β τ N) (i : ℕ) :
    (rec₀.force i).cost ≤ raw N (δ/2+6*τ) := by
  rw [show δ/2+6*τ = δ/2+5*τ+τ by ring]
  exact (rec₀.price i).trans (add b₁ le_rfl (mono b₁.large (by linarith [env.dp,env.tp])))

variable (a₁ : Funds cal₀ C₇ β τ P.N)
    (data : Input cal₀ f β C₇ s H G)
    (lowQ : P.N^(-ξ) ≤ f.Q)
    (paid : Repeat.impulse P.N P.t₁ (Repeat.radius e) ≤
      bulkTraceConst F.base β * wide P.N ((δ+2*τ)/2+τ) 1)

include env data a₁ lowQ paid in
theorem follow
    (g : G ≤ raw P.N (ξ+2*τ)) (ss : f.ss ≤ 1) (side : SignedFlight.Side e i j)
    (rec₀ : Law T P.N δ τ) :
    ∃ o, CoreForce.Follows F P i (CoreForce.orient o (rec₀.force (rec₀.idx
      (s,history P s e.left-history P s e.right)))) (raw P.N (2*ξ+6*τ)) := by
  have b := bill_le env.nonneg env.tp lowQ a₁ g data.gp.le
  have p := (add_le_add paid le_rfl).trans (impulse env.nonneg env.tp a₁ env.lower b)
  obtain ⟨o,h⟩ := CoreForce.follows data ss side rec₀ p
    (errors env.nonneg env.tp a₁ g b) (pos P.hN _).le
  exact ⟨o,h.mono (phase a₁ _)⟩

end
end CoulombR12.FixedForce
