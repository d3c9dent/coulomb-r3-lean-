import CoulombR12.Route.Choose

/-! Conditions from a single admitted history on the selected path. Only the pair on the path needs the short-cell estimate. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}

namespace Frame
variable (d : Frame V a T)

open Probe
attribute [local irreducible] Density.move Force.go
variable {G : Gate P} {s₀ : ℝ} {H₀ : Force T} {Z : ℝ → R3} {X : ℝ → PhasePoint}
    {π : RoughPin → Force T}
variable {c₀ : Sym2 V}

variable {ℓ κ Q : ℝ} {f : ℝ → ℝ}

namespace Pulses
variable {d} (U : Pulses d C N)

structure Story (G : Gate P) (c : Sym2 V) (p : V → RoughPin) (x y : V) (D R ℓ κ s : ℝ) : Prop where
  trail : (d.change (U.forces p)).Trail G c p x y C D R N s
  admissible : ∀ i, d.free c i → p i ∈ U.valid i
  pair : ∀ v j, d.edge v j → U.H.Adj v j → d.free c j → roughDelta N ≤ U.Q j (p j) →
    (d.change (U.forces p)).thin P p v j N s ℓ κ

def stories (G : Gate P) (c : Sym2 V) (E : Set (V → RoughPin)) (x y : V) (D R ℓ κ : ℝ) :=
  ∀ p ∈ E, ∃ s, U.Story G c p x y D R ℓ κ s

theorem reverse (r : U.stories G c₀ E x y D R ℓ κ) : U.stories G c₀ E y x D R ℓ κ := by
  intro p h
  obtain ⟨s,b⟩ := r _ h
  exact ⟨s,(d.change (U.forces p)).flip_trail b.trail,b.admissible,b.pair⟩

theorem admitted (r : U.stories G c₀ E x y D R ℓ κ) :
    ∀ p ∈ E, d.recorded G U.forces c₀ p x y C D R N := by
  intro p h
  obtain ⟨s,b⟩ := r _ h
  exact ⟨s,b.trail⟩

theorem exit (z : d.B = Window.canonical P) (l : d.Terminal U.H c₀ v i j y) :
    d.Exit P U.forces c₀ v i y :=
  ⟨z,l.edge,l.tip,l.inside,l.outside,U.indep (d.clear_pin l.clear),d.force_zero U l.clear⟩

theorem remain (cp : 0 < C) (l : d.Terminal U.H c₀ v i j y)
    (r : U.stories G c₀ E i y D R ℓ κ) : d.remaining P U.forces E v i j y C ℓ κ N := by
  rcases l.rest with ⟨w,h,b,t⟩|k
  · exact .inl ⟨w,h,b,d.stable_pins U.H U.F U.int U.meas (d.clear_pin l.clear) t⟩
  right
  intro p u a₁
  obtain ⟨s,m⟩ := r _ u
  refine ⟨s,(m.trail.pin i l.tip).2.1,?_⟩
  rcases k with ⟨rfl,b,t⟩|⟨rfl,b,t⟩
  · exact m.pair _ _ b t l.other (U.large_q cp ⟨b.1,b.2,t⟩ (m.admissible _ l.other) a₁)
  exact (d.change (U.forces p)).thin_rev (m.pair _ _ b t l.other
    (U.large_q cp ⟨b.1,b.2,t⟩ (m.admissible _ l.other) a₁))

end Pulses
end Frame

end
end CoulombR12.Route
