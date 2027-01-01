import CoulombR12.Short.One

/-! For all sufficiently large particle counts, after fixing the physical background, graph parameters and support. The monitor parameters are chosen before any pin constants. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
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
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}

structure Estimates (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (A : Calibration F.base) (r₁ : Coordinates.Range) (u₀ : Graph.Settings)
    (c d D : ℝ) (m : ℕ) (C L R M K r₀ : ℝ) (V₀ : Set PhasePoint) (n : ℕ) : Prop where
  paths : Uniform F S A r₁ u₀ c d D m C L R M K r₀ n
  single : Exterior.{u} F V₀ C L R M K r₀ n
  several : Long.{u} F V₀ C L R M K r₀ n

theorem thresholds (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :
    ∃ (A : Calibration F.base) (D : ℝ) (m : ℕ), A.Supply.{0} r₁.β ∧ 0 < D ∧
      Represents F (bulkKStar r₁.β) D m ∧
      ∀ c d : ℝ, 0 < c → d ≤ Local.localTime F.M →
      (∀ n, (monitor F S c d D m n).Valid) ∧
      ∀ C L R M K r₀ : ℝ, 1 ≤ C → F.M*T ≤ L → 0 < R → 1 ≤ M → 1 ≤ K → 0 ≤ r₀ →
      ∀ V₀ : Set PhasePoint, MeasurableSet V₀ → (volume : Measure PhasePoint) V₀ < ⊤ →
      ∀ᶠ n : ℕ in atTop, Estimates.{u} F S A r₁ u₀ c d D m C L R M K r₀ V₀ n := by
  obtain ⟨A,supply⟩ := Calibration.exists_uniform.{0} F.base r₁.β
  obtain ⟨D,m,p,rep⟩ := Comparison.uniform F (bulkKStar r₁.β)
  refine ⟨A,D,m,supply,p,rep,fun c d cp dl => ⟨monitor_valid F S cp p.le d m,?_⟩⟩
  intro C L R M K r₀ cost speed rp hM k hr V₀ meas fin
  filter_upwards [uniform F S r₁ u₀ A supply cp dl p.le rep cost speed rp (zero_le_one.trans hM) k r₀,
    exterior.{u} F k rp cost hM hr L meas fin,long.{u} F k rp cost hM hr L meas fin]
    with n x y z
  exact ⟨x,y,z⟩

end
end CoulombR12.Short
