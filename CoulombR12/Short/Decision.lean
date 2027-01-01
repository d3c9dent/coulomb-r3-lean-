import CoulombR12.Short.Exterior

/-! A single discrete comparison choice precedes the choice of root phase, all pin measures and the history event. The long branch retains all the hard forces. -/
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

def based (b : Frame V a T) (z : PhasePoint) : Frame V a T :=
  {b with α := fun _ => z}

def lift (U : Frame.Pulses b C n) (z : PhasePoint) : Frame.Pulses (based b z) C n :=
  ⟨U.H,U.matching,U.F,U.int,U.meas,U.valid,U.Q,U.hard,U.kick,U.rot⟩

def cost (K N : ℝ) (k r : ℕ) :=
  (4 * ENNReal.ofReal K^3)^k * ENNReal.ofReal (N^(-Tree.reserve * r))

def Admits (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m : ℕ)
    (U : Frame.Pulses b C n) (Q : Finset (Sym2 V)) (L R M r₀ : ℝ)
    (ν : V → Measure RoughPin) (μ : V → Measure R3) (E : Set (V → RoughPin))
    (V₀ : Set PhasePoint) (tag : Sym2 V → Bool) (mode : Option Bool) :=
  match mode with
  | none => (∀ i, DensityBound U R M r₀ ν μ i) ∧
      (∀ p ∈ E, ∀ i, Support U V₀ R p i) ∧ (∀ p ∈ E, Dynamics U Q p L)
  | some flag => ∀ e ∈ Q, chordCycleLen b.G e ≤ 300 → tag e = flag →
      Covers F S r₁ u₀ c d D m U e L R M r₀ ν μ E

lemma compare (k : ℕ) (h : 1 ≤ K) (r : ℕ) (N : ℝ) :
    ENNReal.ofReal (N^(-Tree.reserve * r)) * ENNReal.ofReal K^k ≤ cost K N k r := by
  rw [mul_comm]
  have u := ENNReal.one_le_ofReal.mpr h
  apply mul_le_mul_left
  exact pow_le_pow_left' ((le_self_pow₀ u (show 3 ≠ 0 by decide)).trans
    (le_mul_of_one_le_left' (by norm_num))) k

include plan f in
theorem decision (pay : Long.{u} F V₀ C L R M K r₀ n)
    (P : SimpleGraph V) (hr : 0 < r₂) (fan : FanPathBound P M₀)
    (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree P e)
    (size : packK (2*r₂) M₀ ≤ Q.card) (tag : Sym2 V → Bool) :
    ∃ mode : Option Bool, ∀ (z : PhasePoint)
      (U : Frame.Pulses (based b z) C n)
      (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (μ : V → Measure R3) [∀ x, IsProbabilityMeasure (μ x)],
      (∀ x, ν x univ ≤ ENNReal.ofReal K) →
      ∀ E : Set (V → RoughPin), MeasurableSet E →
      Admits F S r₁ u₀ c d D m U Q L R M r₀ ν μ E V₀ tag mode →
      Measure.pi ν E ≤ cost K n (Fintype.card V) r₂ := by
  by_cases q : Available b.G b.tree b.root Q r₂
  · obtain ⟨flag,paths,p⟩ := select q tag
    refine ⟨some flag,?_⟩
    intro z U ν _ μ _ mass E me admit
    exact (selected (b:=based b z) (U:=U) (μ:=μ) plan f mass p P hc me admit).trans
      (compare _ plan.free.cap _ _)
  refine ⟨none,?_⟩
  intro z U ν _ μ _ mass E me admit
  obtain ⟨dom,sup,dyn⟩ := admit
  exact pay (based b z) U P hr fan Q hc size q z f rfl ν μ mass dom E me sup dyn

end
end CoulombR12.Short
