import CoulombR12.AnglePayment.Scale

/-! Fixed-bin near-angle charge on the actual measured-chord shell. The constant precedes n, the choice of compatible histories, and the selected speed bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnglePayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open FirstEquality (power power_plus power_le)
open TreeVolume (Config)
variable {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {B : VlasovBackground}
  {cal : Calibration B} {e : LocalEdge P} {N Y Q C δ G d τ ξ : ℝ}
  {w : Coordinates.Range} {Λ : Finset ℝ} {I : Type} [Fintype I]

open Volume (paired tagged laws)
open Seeds (internal graphOf)
open Returns (Weights Threshold)
open Spread (loose)
open OneChord (spine onTree)
open MeasuredChord (Located)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Section2.Sync.size Scales.levels Density.move

variable {a σ : ℝ}

theorem payment (F : FlowData a σ) (w : Coordinates.Range)
    (cal : Calibration F.base) (A : Graph.Settings) (J₀ : ℕ) (Z M₁ : ℝ)
    (bar : A.Tbar = a) (zn : 0 ≤ Z) (mp : 0 ≤ M₁)
    (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} {d M ε v η D c d₁ D₁ β : ℝ} {k b m : ℕ}
      {Λ : Finset ℝ} {J₁ : Set PhasePoint} {W : Weights}
      {S : Threshold W (Initial.law F.extended)}
      {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X},
      ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁ →
      ∀ {H : Full n} {a₀ : Specification.Route w H},
      (graphOf a₀).edgeSet.ncard ≤ J₀ →
      ∀ (h : Anchor.Mount a₀), (∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i) →
      ∀ x y, loose a₀ (x,y) → ∀ L : Volume.Shell a₀.q,
      ∀ (Q₀ : ℝ), 0 < Q₀ → ∀ (clock : (spine a₀ → RoughPin) → ℝ)
        (E : Set (Config (spine a₀) × PhasePoint)), IsCompact E →
        (∀ t z, (t,z) ∈ E → Located obs cal d M ε v η k b J₁ h x y L M₁ Q₀ clock t z) →
        Paid cal A w n Q₀ (onTree a₀ (laws w cal A v L a₀.F)) E K := by
  obtain ⟨K,k,q⟩ := MeasuredChord.payment F w cal A J₀ Z M₁ bar zn mp fine wide
  refine ⟨K,k,?_⟩
  filter_upwards [q,eventually_ge_atTop (3:ℕ)] with n f nn
    X d M ε v η D c d₁ D₁ β k b m Λ J₁ W S obs info H a₀ size h plain x y chord L Q₀ qp clock E compact live
  exact scale wide (by exact_mod_cast nn) qp (f info size h plain x y chord L Q₀ qp clock E compact live)

end
end CoulombR12.AnglePayment
