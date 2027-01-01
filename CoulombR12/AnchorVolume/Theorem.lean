import CoulombR12.AnchorVolume.Locate

/-! Anchor payment for the measured pair and the union of all admitting histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

open AnchorFlight (Setup Peak date motion Board fee estimate measured board paper_sizes)
open CoulombR12.Tree (μ₀ μ₁)
variable {U₀ : Passages.Graph.Settings} {U : RoughSpatialField} {clock : (I → RoughPin) → ℝ}

variable [Fintype I]

def Majorant (ν : I → Measure RoughPin) (E : Set (Config I × PhasePoint))
    (b : ℝ) (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) (J : ℝ≥0∞) :=
  ∃ f : Config I → ℝ≥0∞, Measurable f ∧
    (∀ q z, (q,z) ∈ E → ∀ v : ℝ≥0∞, (∀ y, ‖y-z‖ ≤ b → v ≤ g (q.1,y)) → v ≤ f q) ∧
    (∫⁻ q, f q ∂(Measure.pi ν).prod volume) ≤ J

omit [Fintype I] in
/-- Lemma l:anchorvolume and equation eq:anchorpayment. The constant
precedes N, the compact restriction, the factor and the measures. D
is the density multiplier in eq:roughdensity. No symmetry of the pin
measures or limiting choice of the initialization is used. -/
theorem lemma_anchorvolume (w : Coordinates.Range)
    (cal : Calibration B.toVlasovBackground) (U₀ : Passages.Graph.Settings)
    (mp : 0 ≤ M) (zn : 0 ≤ Z) (fine : U₀.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀)
    (m : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {G : SimpleGraph V} (f : Anchor.Frame G I), Fintype.card V ≤ m →
      ∀ (U : RoughSpatialField), Kick.FieldOnInterval B U →
      ∀ (Q r D : ℝ), 0 < Q → 0 < r →
      ∀ (ν : I → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)],
        DensityBound B r D (ν f.slot) →
      ∀ (clock : (I → RoughPin) → ℝ) (E : Set (Config I × PhasePoint)), IsCompact E →
        (∀ q z, (q,z) ∈ E → Witness w cal U₀ Z M Q n f clock q z) →
      ∀ (g : (I → RoughPin) × PhasePoint → ℝ≥0∞), Measurable g →
      ∀ J : ℝ≥0∞, Sections f.slot ν E (R (2*μ₁) n) (1+Z) (width cal Z*Q) g J →
        Majorant ν E (R (2*μ₁) n) g (K * ENNReal.ofReal D * ENNReal.ofReal (Q^2) * J) := by
  refine ⟨price cal Z M m,finite cal Z M m,?_⟩
  filter_upwards [board w cal M m (paper_sizes U₀.pp fine) U₀.ap zn,
    eventually_gt_atTop (0:ℕ)] with n b nn V I _ _ _ G f card U fld Q r D qp rp ν _ ctrl
      clock E h live g mg J sections
  have c := AnchorFlight.fee_pos cal mp m
  exact payment h mg (by positivity) (Rp _ (by exact_mod_cast nn))
    (locate b card mp wide fld live) sections (width_pos cal zn) qp ctrl rp

end
end CoulombR12.AnchorVolume
