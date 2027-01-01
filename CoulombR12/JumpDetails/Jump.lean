import CoulombR12.JumpDetails.Event

/-! Lemma encounter:jump. A single threshold coefficient before the height floor and any loss. The smallness tolerance is fixed, so both little-o assumptions suffice. -/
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

theorem lemma_jump (S : Threshold W₀ (Initial.law F.extended))
    (hyp : Returns.Hypotheses W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M)
    (u : A.ψ ≤ 1) (l : τ ≤ 1/8) :
    ∃ C δ c₂ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < c₂ ∧
    ∀ ξ η : ℝ, 0 < ξ → 0 < η → ∀ᶠ n : ℕ in atTop,
      Comparison F cal w.β (center cal M) C δ ξ n ∧
      Cost F S n cal w A M C c₂ ξ η ∧
      ∀ q h : ℝ, ∀ Y : Set Sample,
        (∀ y ∈ Y, LargeDeflection.Occurs F S n cal w A M τ c₂ q h y) →
        switched F.base w A n q h Y ≤ ENNReal.ofReal
          ((n:ℝ)^(-1-LargeDeflection.varpi A.ψ/6+η)) := by
  obtain ⟨c,_,_,cp,weak,strong⟩ := LargeDeflection.common_threshold S hyp cal w A mp u l
  have bound := ScatterPrice.center_one cal M
  refine ⟨ScatteredPair.price F cal w.β (center cal M),ScatteredPair.tolerance cal (center cal M),
    ScatterPrice.c₂ F cal w.β M c,ScatteredPair.price_pos F cal w.β bound,
    ScatteredPair.tolerance_pos cal bound F.base.hT,cp,?_⟩
  intro ξ η xp ep
  filter_upwards [uniform F cal w.β (center cal M) xp,weak ξ η xp ep,strong η ep]
    with n physical low high
  exact ⟨physical,fun q h r D qp g dn Y all => low q h r D qp g dn Y
    (fun y hy => admit_event dn (all y hy)),high⟩

end
end CoulombR12.JumpDetails
