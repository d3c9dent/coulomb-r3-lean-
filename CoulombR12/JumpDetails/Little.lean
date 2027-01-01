import CoulombR12.JumpDetails.Physical

/-! The literal little-o form of part (i), for arbitrary speed, tolerance and primitive-bound sequences. The constant is independent of those sequences. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.JumpDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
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

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open ScatteredPair (follows)
open ScatterPrice (switched center)
open KeplerVolume (Sample)
open PinMoment (pin)
open ComparisonVisit (observation)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ : ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open Asymptotics

theorem little (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ)
    (cp : 1 ≤ C₇) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ∀ p d Q : ℕ → ℝ,
    p =o[atTop] Q → d =o[atTop] Q → ∀ᶠ n : ℕ in atTop,
    ∀ (P : GroupSystem n), P.N = n → Actual F.base P →
    ∀ (e : LocalEdge P) (f : Profile P e.left e.right), Match cal f → f.Q = Q n →
      ∀ s ∈ Icc 0 P.t₁, P.r e.left e.right s ≤ C₇*f.p →
        CoreEstimate.raw P e s ≤ CoreEstimate.range F.base β → P.N^ξ ≤ f.Dscale →
        radius P.N f.Q ≤ p n → 0 ≤ d n → signal F.base e P.t₁ ≤ 2*d n →
          (∀ t ∈ Icc 0 P.t₁, f.lag/3 ≤ |t-s| → P.r e.left e.right t ≤ p n →
            ∃ v ∈ uIcc s t, v ∈ Icc 0 P.t₁ ∧ f.lag/4 ≤ |v-s| ∧
              ‖ScatteredPair.difference F e s v (ScatteredPair.side s v)‖ ≤ C*(p n+d n)) ∧
          (halfCore P.N f.Q ≤ s → f.ss ≤ 1 →
            follows F P e.left s (ScatteredPair.left e s false) (C*(radius P.N f.Q+d n)) ∧
            follows F P e.right s (ScatteredPair.right e s false) (C*(radius P.N f.Q+d n))) := by
  refine ⟨_,ScatteredPair.price_pos F cal β cp,?_⟩
  intro ξ xp p d Q ps ds
  have small := ScatteredPair.tolerance_pos cal cp F.base.hT
  filter_upwards [uniform F cal β C₇ xp,ps.def small,ds.def small] with n pay ph dh
  intro P size act e f fit sp s date h bound level floor dn ext
  rw [←sp,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos f.hQ] at ph dh
  exact pay P size act e f fit s date h bound level _ _ floor
    ((le_abs_self _).trans ph) dn ((le_abs_self _).trans dh) ext

end
end CoulombR12.JumpDetails
