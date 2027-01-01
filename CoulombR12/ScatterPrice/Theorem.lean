import CoulombR12.ScatterPrice.Price

/-! The full switched cost with the root phase, for either actual visits or independent incoming hits. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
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

/-- Lemma encounter:jump (ii). The fixed c₂ is chosen before both the
exponent floor and the arbitrary subpower loss. r denotes P and D denotes B.
All histories admitting a sample are allowed, with no stopping-time density. -/
theorem lemma_jump_ii (S : Threshold W₀ (Initial.law F.extended))
    (ret : Returns.returnCondition W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M) (cp : 0 < c)
    (safe : LaunchCost.Safe F S c) :
    0 < c₂ F cal w.β M c ∧ ∀ ξ η : ℝ, 0 < ξ → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∀ q h r D : ℝ, 0 < q → (n:ℝ)^ξ ≤ h → 0 ≤ D →
    ∀ Y : Set Sample, (∀ y ∈ Y, Observed F S n cal w A M c q h r D y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal
        ((n:ℝ)^(-1+η)*(effective n q/h)*((r+D)/q)^2) := by
  refine ⟨c₂_pos F cal w.β M cp,?_⟩
  intro ξ η xp ep
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have cap := budgets S cal w A mp cp safe ret (half_pos ep)
  have big := ScatteredPair.large cal w.β (center cal M) xp
  have l := limit_nn F cal w.β A.Tbar M
  have coeff := coefficient_pos cal w.β A
  have fee := PinMoment.log_budget (show η/2 < η by linarith) (mul_nonneg coeff.le l) 1
  filter_upwards [cap,h.eventually big,h.eventually fee,h.eventually_ge_atTop (infR F.base w.β)]
    with n money large paid lower q h r D qp level dp Y all
  have nn := large.funds.size
  have np : 0 < (n:ℝ) := by linarith
  have hp := (Real.rpow_pos_of_pos np _).trans_le level
  have j := price nn ((div_le_one np).mpr lower) (half_pos ep).le cp qp hp mp dp xp
    large level money all
  rw [pow_one] at paid
  rw [←formula np qp]
  exact j.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right paid (div_pos qp hp).le) (sq_nonneg _)))

theorem fixed_threshold (S : Threshold W₀ (Initial.law F.extended))
    (ret : Returns.returnCondition W₀ F.toDensity) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (mp : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ LaunchCost.Safe F S c ∧
    0 < c₂ F cal w.β M c ∧ ∀ ξ η : ℝ, 0 < ξ → 0 < η →
    ∀ᶠ n : ℕ in atTop, ∀ q h r D : ℝ, 0 < q → (n:ℝ)^ξ ≤ h → 0 ≤ D →
    ∀ Y : Set Sample, (∀ y ∈ Y, Observed F S n cal w A M c q h r D y) →
      switched F.base w A n q h Y ≤ ENNReal.ofReal
        ((n:ℝ)^(-1+η)*(effective n q/h)*((r+D)/q)^2) := by
  obtain ⟨c,cp,i⟩ := LaunchCost.safe F S
  exact ⟨c,cp,i,lemma_jump_ii S ret cal w A mp cp i⟩

end
end CoulombR12.ScatterPrice
