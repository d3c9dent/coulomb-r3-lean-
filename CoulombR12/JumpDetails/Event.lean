import CoulombR12.JumpDetails.Physical

/-! The event charged at the switch includes a comparison-only observation with the same constant as the physical estimate. The two thresholds are inclusive on the weak side. -/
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

def qStar (c s : ℝ) := c*s^2
def cStar (c s : ℝ) := c*s^4

def Event (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M C c₂ q h r D : ℝ) (y : Sample) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (f : Profile P e.left e.right),
    ScatterPrice.Data F S cal w A M q h r D f y ∧
    (f.Q ≤ qStar c₂ (S.s n) ∨ f.Dscale ≤ cStar c₂ (S.s n)*effective P.N f.Q) ∧
    (observation F e (pin y.2.1) f.lag (C*(r+D)) ∨
      (f.ss ≤ 1 ∧ halfCore P.N f.Q ≤ pin y.2.1 ∧
        LaunchReading.Independent F e (pin y.2.1) f.lag r) ∨
      (∃ t ∈ Icc 0 P.t₁, f.lag/3 ≤ |t-pin y.2.1| ∧ P.r e.left e.right t ≤ r))

theorem admit_event {y : Sample} (dn : 0 ≤ D)
    (event : Event F S n cal₀ w A₁ M (ScatteredPair.price F cal₀ w.β (center cal₀ M))
      (ScatterPrice.c₂ F cal₀ w.β M c) q h r D y) :
    ScatterPrice.Observed F S n cal₀ w A₁ M c q h r D y := by
  obtain ⟨P,e,f,d,weak,g⟩ := event
  refine ⟨P,e,f,d,weak,?_⟩
  rcases g with ⟨t,ht,far,b⟩|independent|physical
  · have pr := ScatteredPair.price_pos F cal₀ w.β (ScatterPrice.center_one cal₀ M)
    have rn := (Marks.radius_pos P.hN f.hQ).trans_le d.floor
    refine Or.inr ⟨t,ht,far,b.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg rn.le dn))⟩
    unfold LaunchReading.allowance
    linarith only [pr]
  · exact Or.inl (Or.inr independent)
  exact Or.inl (Or.inl physical)

def Cost (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M C c₂ ξ η : ℝ) :=
  ∀ q h r D : ℝ, 0 < q → (n:ℝ)^ξ ≤ h → 0 ≤ D → ∀ Y : Set Sample,
    (∀ y ∈ Y, Event F S n cal w A M C c₂ q h r D y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal
        ((n:ℝ)^(-1+η)*(effective n q/h)*((r+D)/q)^2)

end
end CoulombR12.JumpDetails
