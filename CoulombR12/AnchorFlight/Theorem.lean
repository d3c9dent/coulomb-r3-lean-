import CoulombR12.AnchorFlight.Physical
import CoulombR12.Tree.Field

/-! Uniform anchor comparison with the R12 exponents and the measured relative pin for all heights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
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
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

open CoulombR12.Tree (μ₀ μ₁)

lemma paper_sizes (pp : 0 < ψ) (fine : ψ ≤ μ₁) :
    Sizes μ₁ (ψ/1000) μ₀ := by
  have a : 0 < μ₁ ∧ μ₁ < 1/12 ∧ μ₁*10^6 = μ₀ := by
    norm_num [Tree.μ₀,Tree.μ₁,Tree.d₀,Fan.η]
  exact ⟨a.1,a.2.1,by positivity,by linarith only [fine,a.1,a.2.2]⟩

/-- Lemma l:anchoraccurate. The exponent χ in the preceding general
estimates is now the manuscript's μ₁. The two radii in the conclusion
are precisely B₁ and B₂. All choices inside an initialization ball are
covered simultaneously. -/
theorem lemma_anchoraccurate (w : Coordinates.Range)
    (cal : Calibration B.toVlasovBackground) (U₀ : Passages.Graph.Settings)
    (mp : 0 ≤ M) (zn : 0 ≤ Z) (fine : U₀.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀)
    (m : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {G : SimpleGraph V} (f : Anchor.Frame G I), Fintype.card V ≤ m →
      ∀ (U : RoughSpatialField), Kick.FieldOnInterval B U →
      ∀ (P : GroupSystem n) (e : LocalEdge P) {Λ : Finset ℝ} {d m₀ : ℝ},
      Dates.Ready cal U₀ w.p Λ d m₀ P → ¬Passages.Marks.marked B.toVlasovBackground U₀.ψ e →
      ∀ (φ : V → Fin n) (p : I → RoughPin), Setup w B U₀.A Z μ₁ μ₀ P e f φ p →
      (p f.slot).1 ≤ P.t₁ →
      (P.N^(-U₀.ψ/100) ≤ Passages.Angles.primary e → (p f.slot).1 ∈ Dates.band e M) →
      ∀ z, ‖z-history P (date f p) e.left‖ ≤ R (2*μ₁) n →
        Conclusion f B U P φ p (motion f cal Z n p z) C H μ₁ := by
  refine ⟨fee cal M m,reach cal Z,fee_pos cal mp m,?_,?_⟩
  · exact (show 0 < 2*(1+Z)+B.L0 by positivity [B.hL0]).trans_le (le_max_right ..)
  filter_upwards [board w cal M m (paper_sizes U₀.pp fine) U₀.ap zn] with
    n b V I _ _ _ G f card U fld P e Λ d m₀ r off φ p a ht selected z i
  obtain ⟨F,h,qp⟩ := measured r mp wide off a.large ht selected
  exact estimate a b card h qp fld i

end
end CoulombR12.AnchorFlight
