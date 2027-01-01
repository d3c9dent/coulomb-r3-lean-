import CoulombR12.LargeDeflection.Theorem

/-! Uniform physical comparison for all sufficiently large sample sizes. The chosen side depends on the observation date. The incoming comparison needs no distant hit. -/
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

def Comparison (F : FlowData a T) (cal : Calibration F.base) (β C₇ C δ ξ : ℝ) (n : ℕ) : Prop :=
  ∀ (P : GroupSystem n), P.N = n → Actual F.base P →
    ∀ (e : LocalEdge P) (f : Profile P e.left e.right), Match cal f →
      ∀ s ∈ Icc 0 P.t₁, P.r e.left e.right s ≤ C₇*f.p →
        CoreEstimate.raw P e s ≤ CoreEstimate.range F.base β → P.N^ξ ≤ f.Dscale →
        ∀ r D : ℝ, radius P.N f.Q ≤ r → r ≤ δ*f.Q →
          0 ≤ D → D ≤ δ*f.Q → signal F.base e P.t₁ ≤ 2*D →
          (∀ t ∈ Icc 0 P.t₁, f.lag/3 ≤ |t-s| → P.r e.left e.right t ≤ r →
            ∃ v ∈ uIcc s t, v ∈ Icc 0 P.t₁ ∧ f.lag/4 ≤ |v-s| ∧
              ‖ScatteredPair.difference F e s v (ScatteredPair.side s v)‖ ≤ C*(r+D)) ∧
          (halfCore P.N f.Q ≤ s → f.ss ≤ 1 →
            follows F P e.left s (ScatteredPair.left e s false) (C*(radius P.N f.Q+D)) ∧
            follows F P e.right s (ScatteredPair.right e s false) (C*(radius P.N f.Q+D)))

theorem uniform (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) (xp : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, Comparison F cal β C₇ (ScatteredPair.price F cal β C₇)
      (ScatteredPair.tolerance cal C₇) ξ n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (ScatteredPair.large cal β C₇ xp)] with n large
  intro P size act e f fit s date central bound level r D floor small dn off ext
  have h : ScatteredPair.Pin cal f β C₇ ξ s r D :=
    ⟨fit,act,date,central,bound,level,floor,small,ext,dn,off⟩
  rw [←size] at large
  refine ⟨?_,fun hs ss => ScatteredPair.incoming large xp h ss hs⟩
  intro t ht far hit
  obtain ⟨⟨v,hv,l,vt,b⟩,_⟩ := ScatteredPair.lemma_jump_i large xp h ht far hit
  refine ⟨v,hv,vt,l,?_⟩
  rw [ComparisonVisit.same_side hv ((by positivity [f.law.lp] : 0 < f.lag/4).trans_le l)]
  exact b

end
end CoulombR12.JumpDetails
