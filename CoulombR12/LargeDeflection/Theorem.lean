import CoulombR12.LargeDeflection.Price

/-! The strong-deflection cost at a common fixed threshold, including all three unmarked tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LargeDeflection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}
variable {v₀ Z J U : ℝ}
open ScatterPrice (switched coefficient)
open PlainJump (Frame)
open Passages.Marks (low weight noMark marked)

/-- Lemma encounter:jump (iii). The threshold factor is arbitrary and fixed
before the allowed loss. There is no rate assumption on the selected s_N. -/
theorem lemma_jump_iii (S : Threshold W₀ (Initial.law F.extended))
    (hyp : Returns.Admissible W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ)
    (u : A.ψ ≤ 1) (l : τ ≤ 1/8) (cp : 0 < c) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ q h : ℝ, ∀ Y : Set Sample,
      (∀ y ∈ Y, Occurs F S n cal w A M τ c q h y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal ((n:ℝ)^(-1-varpi A.ψ/6+η)) := by
  intro η ep
  obtain ⟨δ,g⟩ := choose A.pp u l ep
  filter_upwards [ready S cal w A M hyp cp g] with n b q h Y all
  exact price b cp g all

/-- Parts (ii) and (iii) at exactly the same threshold, under (M), (E), (W).
No measurability of the set of histories and no control on a conditioned law
at the center time is required. -/
theorem common_threshold (S : Threshold W₀ (Initial.law F.extended))
    (hyp : Returns.Hypotheses W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M)
    (u : A.ψ ≤ 1) (l : τ ≤ 1/8) :
    ∃ c : ℝ, 0 < c ∧ LaunchCost.Safe F S c ∧ 0 < c₂ F cal w.β M c ∧
    (∀ ξ η : ℝ, 0 < ξ → 0 < η → ∀ᶠ n : ℕ in atTop, ∀ q h r D : ℝ,
      0 < q → (n:ℝ)^ξ ≤ h → 0 ≤ D → ∀ Y : Set Sample,
      (∀ y ∈ Y, ScatterPrice.Observed F S n cal w A M c q h r D y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal
        ((n:ℝ)^(-1+η)*(effective n q/h)*((r+D)/q)^2)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ q h : ℝ, ∀ Y : Set Sample,
      (∀ y ∈ Y, Occurs F S n cal w A M τ (c₂ F cal w.β M c) q h y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal ((n:ℝ)^(-1-varpi A.ψ/6+η)) := by
  obtain ⟨c,cp,safe,pos,weak⟩ := ScatterPrice.fixed_threshold S hyp.returns cal w A mp
  exact ⟨c,cp,safe,pos,weak,lemma_jump_iii S hyp.admissible cal w A M u l pos⟩

end
end CoulombR12.LargeDeflection
