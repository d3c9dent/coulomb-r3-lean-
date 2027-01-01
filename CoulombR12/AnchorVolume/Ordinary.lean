import CoulombR12.AnchorVolume.Theorem
import CoulombR12.Volume.Ordinary

/-! At the manuscript's ordinary pin law the only loss in the anchor payment is a fixed cubic logarithm. -/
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

open CoulombR12.Volume (ordinaryLaw ordinary_fees extent extent_pos constant)
open Coordinates.Range (Branch)

lemma density (w : Coordinates.Range) (B : CoulombR12.IntervalBackground)
    (U₀ : Passages.Graph.Settings) (bar : U₀.Tbar = B.Tbar) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Full n} (q : Branch H) {η : ℝ}, 0 ≤ η → η ≤ 1/18 →
      ∀ i : Ed q, DensityBound B (extent w B.toVlasovBackground)
        (constant w B.toVlasovBackground U₀ * Real.log n ^ 3)
        (ordinaryLaw w B.toVlasovBackground U₀ η q i) := by
  filter_upwards [ordinary_fees w B.toVlasovBackground U₀] with n c H q η y u i
  have h := (c.control q y u i).dom
  rw [bar] at h
  exact h

theorem ordinary (w : Coordinates.Range)
    (cal : Calibration B.toVlasovBackground) (U₀ : Passages.Graph.Settings)
    (bar : U₀.Tbar = B.Tbar) (mp : 0 ≤ M) (zn : 0 ≤ Z)
    (fine : U₀.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) (m : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {G : SimpleGraph V} (f : Anchor.Frame G I), Fintype.card V ≤ m →
      ∀ (U : RoughSpatialField), Kick.FieldOnInterval B U →
      ∀ (Q : ℝ), 0 < Q →
      ∀ {H : Full n} (q : Branch H) (i : Ed q) {η : ℝ}, 0 ≤ η → η ≤ 1/18 →
      ∀ (ν : I → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)],
        ν f.slot = ordinaryLaw w B.toVlasovBackground U₀ η q i →
      ∀ (clock : (I → RoughPin) → ℝ) (E : Set (Config I × PhasePoint)), IsCompact E →
        (∀ q z, (q,z) ∈ E → Witness w cal U₀ Z M Q n f clock q z) →
      ∀ (g : (I → RoughPin) × PhasePoint → ℝ≥0∞), Measurable g →
      ∀ J : ℝ≥0∞, Sections f.slot ν E (R (2*μ₁) n) (1+Z) (width cal Z*Q) g J →
        Majorant ν E (R (2*μ₁) n) g
          (K * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal (Q^2) * J) := by
  obtain ⟨K,hK,c⟩ := lemma_anchorvolume w cal U₀ mp zn fine wide m
  let d := constant w B.toVlasovBackground U₀
  have dp : 0 ≤ d := zero_le_one.trans (le_max_left ..)
  refine ⟨K * ENNReal.ofReal d,ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [density w B U₀ bar,c] with n pay allow
    V I _ _ _ G f card U fld Q qp H q i η a b ν _ law clock E h live g mg J l
  rw [mul_assoc K,←ENNReal.ofReal_mul dp]
  exact allow f card U fld Q _ _ qp (extent_pos w B.toVlasovBackground) ν
    (by rw [law];exact pay q a b i) clock E h live g mg J l

end
end CoulombR12.AnchorVolume
