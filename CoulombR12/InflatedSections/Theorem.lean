import CoulombR12.InflatedSections.Supremum

/-! Uniform conditional section bound on the supremum over real histories, including both endpoints of the power interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InflatedSections
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 SimpleGraph
open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}
open Rays ForceTree Inflate
variable {M₁ M ρ X : ℝ} {J : SimpleGraph V} {mat : Rays.Matching J}
    {pred : V → V} {I : Finset V} {ν : V → Measure RoughPin}
set_option maxRecDepth 4096

/-- Lemma encounter:inflate. The coordinates outside I, including the
root, are fixed arbitrarily. For each fixed X ≥ 1 the per-edge bound is
1/(X ⌈log N⌉) on the ordinary law, also for the bridge majorant.
The same measurable function is valid simultaneously at all powers. -/
theorem lemma_inflate (w : Coordinates.Range) (u : Graph.Settings)
    (F : FlowData u.Tbar T) (A : Calibration F.base) (supply : A.Supply.{0} w.β)
    (sm : 100*u.ψ ≤ 1/3) (eps : A.tol ≤ u.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (cen : 0 ≤ M₁)
    (zp : 0 < u.ζ) (low : 0 ≤ min u.κ (10*u.a)) (xp : 1 ≤ X) :
    ∀ᶠ C : ℝ in atTop, ∀ (M K L : ℝ), 0 ≤ K → 0 ≤ L →
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {I : Finset V}
      {b : Frame V u.Tbar T} {ν : V → Measure RoughPin} [∀ i, SigmaFinite (ν i)]
      {pred : V → V} {J : SimpleGraph V}, b.B = Window.canonical F.toDensity →
    (∀ i ∈ I, b.edge (pred i) i) → Unspecified w F.base u n ν I →
    ∀ mat : Rays.Matching J,
      let f := value F w u Λ C M₁ M K L n b mat pred I
      (∃ g, Measurable g ∧ (∀ ρ ∈ Icc (1:ℝ) (5/4), f ρ ≤ g) ∧
        ∀ p, lmarginal ν I g p ≤ Inflate.price n X ^ I.card) ∧
      ∀ ρ ∈ Icc (1:ℝ) (5/4), ∀ p, lmarginal ν I (f ρ) p ≤
        Inflate.price n X ^ I.card ∧ Inflate.price n X ^ I.card ≤ 1 := by
  filter_upwards [ForceTree.limits F A w u supply rfl sm eps pos cen] with C h M K L kp lp
  filter_upwards [h M K L kp lp,Inflate.lemma_inflate w F.base (Window.canonical F.toDensity)
    u zp low xp] with n lim bnd V _ _ I b ν _ pred J field edge free mat
  have pay := bnd field edge free (pulses b C n J mat)
  let g := upper (pulses b C n J mat) pred I u.ζ
  have le (ρ : ℝ) (hρ : ρ ∈ Icc (1:ℝ) (5/4)) :
      value F w u Λ C M₁ M K L n b mat pred I ρ ≤ g :=
    control lim field zp low rfl edge hρ.1 hρ.2
  exact ⟨⟨g,pay.1,le,pay.2.1⟩,fun ρ hρ p =>
    ⟨(lmarginal_mono (le ρ hρ) p).trans (pay.2.1 p),pay.2.2.1⟩⟩

end
end CoulombR12.InflatedSections
