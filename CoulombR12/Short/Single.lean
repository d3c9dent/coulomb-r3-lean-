import CoulombR12.Short.Many

/-! A single chord outside a frozen subtree, including when the outside path has at least eight edges. -/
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
variable {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}

def singleCost (K N : ℝ) (k : ℕ) :=
  let J := ENNReal.ofReal K^k
  2 * ENNReal.ofReal (N^(-Tree.reserve)) * J * J * J * J

def Single (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (v y : V) (L R M r₀ : ℝ)
    (ν : V → Measure RoughPin) (μ : V → Measure R3) (E : Set (V → RoughPin))
    (V₀ : Set PhasePoint) (active : V → Prop) :=
  (chordCycleLen b.G s(v,y) ≤ 300 ∧ (∀ i, b.free s(v,y) i → active i) ∧
    Charged F S r₁ u₀ c d D m U v y L R M r₀ ν μ E) ∨
  ((∀ i, ¬active i → ∀ j ∈ (treePath b.G b.tree b.root i).support, ¬active j) ∧
    8 ≤ (treePath b.G b.tree v y).edges.countP (roughExteriorEdge active) ∧
    (∀ x, active x → DensityBound U R M r₀ ν μ x) ∧
    (∀ p ∈ E, ∀ i, active i → Support U V₀ R p i) ∧ (∀ p ∈ E, Dynamics U {s(v,y)} p L))

lemma cheaper (hK : 1 ≤ K) (h : 1 ≤ N) (k : ℕ) :
    ENNReal.ofReal (gain N)*ENNReal.ofReal K^k ≤ singleCost K N k := by
  have a := ENNReal.ofReal_le_ofReal (Route.weaker h)
  have j := one_le_pow₀ (ENNReal.one_le_ofReal.mpr hK) (n:=k)
  apply le_trans _ (le_mul_of_one_le_right' j)
  apply le_trans _ (le_mul_of_one_le_right' j)
  apply le_trans _ (le_mul_of_one_le_right' j)
  exact mul_le_mul_left (a.trans (le_mul_of_one_le_left' (by norm_num))) _

include plan f mass in
theorem fixed (pay : Exterior.{u} F V₀ C L R M K r₀ n)
    (ne : v ≠ y) (no : ¬b.G.Adj v y) (root : b.α = fun _ => v₀)
    (me : MeasurableSet E) (active : V → Prop) [DecidablePred active]
    (fixed : {i // ¬active i} → RoughPin)
    (g : Single F S r₁ u₀ c d D m U v y L R M r₀ ν μ E V₀ active) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      singleCost K n (Fintype.card V) := by
  rcases g with ⟨k,avoid,h⟩|⟨closed,count,dom,sup,dyn⟩
  · exact (h.fixed plan f ne no k mass me active avoid fixed).trans
      (cheaper plan.free.cap plan.free.large _)
  exact pay b U v y active fixed closed count v₀ f root ν μ mass dom E me sup dyn

end
end CoulombR12.Short
