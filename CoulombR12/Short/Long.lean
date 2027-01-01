import CoulombR12.Short.Dynamics

/-! The long alternative holds uniformly in the vertex set, tree and labels. The short alternative is decided by the graph before knowing the root phase. -/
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

def Long (F : FlowData a T) (V₀ : Set PhasePoint) (C L R M K r₀ : ℝ) (n : ℕ) :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (b : Frame V a T)
    (U : Frame.Pulses b C n) (P : SimpleGraph V) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ Q : Finset (Sym2 V), (∀ e ∈ Q, IsPresentChord b.G b.tree P e) →
    packK (2*r) M₀ ≤ Q.card →
    ¬Available b.G b.tree b.root Q r →
    ∀ z : PhasePoint, b.B = Window.canonical F.toDensity → b.α = (fun _ => z) →
    ∀ (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (μ : V → Measure R3) [∀ x, IsProbabilityMeasure (μ x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal K) →
    (∀ x, DensityBound U R M r₀ ν μ x) →
    ∀ E : Set (V → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ v, Support U V₀ R p v) →
    (∀ p ∈ E, Dynamics U Q p L) →
    Measure.pi ν E ≤ (4 * ENNReal.ofReal K^3)^Fintype.card V *
      ENNReal.ofReal ((n:ℝ)^(-Tree.reserve * r))

variable (F : FlowData a T) (hK : 1 ≤ K) (hR : 0 < R) (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hr : 0 ≤ r₀) (L : ℝ)
    (meas : MeasurableSet V₀) (fin : (volume : Measure PhasePoint) V₀ < ⊤)

include hK hR hC hM hr meas fin

set_option maxHeartbeats 4800000 in
theorem long : ∀ᶠ n : ℕ in atTop, Long.{u} F V₀ C L R M K r₀ n := by
  have cp := (zero_lt_one.trans_le hC).trans_le (le_max_right L C)
  have reg := Tree.regular F.toDensity F.ha.le (F.ha.trans_le F.haT).le
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Tree.many.{u} hK reg hR cp hM hr meas fin)] with n pay
  intro V _ _ b U P r M₀ pos fan Q present size notShort z field root ν _ μ _ mass dom E me sup dyn
  refine pay b.G b.tree b.root P pos fan Q present size U.H U.matching U.F U.int U.meas
    z ν μ mass dom E me (fun p h v => supporting field root (sup p h v))
    (fun p h => dynamic field root (dyn p h)) ?_
  exact fun L nd len sh ord => (notShort ⟨L,nd,len,sh,ord⟩).elim

end
end CoulombR12.Short
