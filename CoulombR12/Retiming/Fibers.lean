import CoulombR12.Retiming.Tests
import CoulombR12.Retiming.Reset

/-! Transfer the physical event on each root section to the finite reference product. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

open Passages
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open Returns (Weights Threshold)
open Passages.Angles (Calibration)
variable {F : FlowData a T} {w₀ : Coordinates.Range} {u₀ : Graph.Settings}
    {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {x₀ : CoulombR3.Section4.Marginal.Free n} {σ : V → Fin n}
    {W : Weights} {s₀ : Threshold W (Initial.law F.extended)}
    {cal : Calibration F.base} {Λ : Finset ℝ} {K K₀ K₁ D₀ d₁ c r₀ : ℝ}
    {m M₀ r₁ k : ℕ} {μ : V → Measure R3} {E : Set (V → RoughPin)}
    {J J₀ : SimpleGraph V} {u₁ : PhasePoint} {Q₀ : Finset (Sym2 V)}
    {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}
variable (clean₀ : avoid b M s(x,y))

variable {E' : Set (V → RoughPin)} {Z₁ : Set ((V → RoughPin) × PhasePoint)}
    {mode : Option Bool} {tag : Sym2 V → Bool} {H₁ H₂ H₃ H₄ : ℝ}


variable [∀ i, IsFiniteMeasure (ν i)]
    (lo : a ≤ 1) (hi : T ≤ 1) (pos : 0 < L)

include d lo hi pos in
theorem transport_measure (me : MeasurableSet E')
    (speed : ∀ p ∈ E, Bounded U p L)
    (given : ∀ p ∈ E', A.pins p ∈ E ∧ ∀ i ∈ M, (p i).1 ∈ Icc (-a) T) :
    ∃ G, MeasurableSet G ∧ Carries U A E G ∧
      Measure.pi (gross ν M a T) E' = Measure.pi (net ν M a T (2*L)) G := by
  have sig := sigma (ν:=ν) M a T
  obtain ⟨f,m,h⟩ := associate d (full_law ν M a T) A (Schedule.direct M)
  let G := f.symm ⁻¹' E'
  have mg : MeasurableSet G := me.preimage f.symm.measurable
  have g : Carries U A E G := by
    intro q t
    obtain ⟨e,v⟩ := given (f.symm q) t
    refine ⟨f.symm q,e,v,?_⟩
    simpa using h (f.symm q)
  refine ⟨G,mg,g,?_⟩
  rw [←restrict G mg (confined d g speed lo hi pos),←m.measure_preimage mg.nullMeasurableSet]
  simp [G,Set.preimage_preimage]

def Covers (a T : ℝ) (A : Schedule M) (Z₀ Z₁ : Set ((V → RoughPin) × PhasePoint)) :=
  ∀ p z, (p,z) ∈ Z₀ → (A.pins p,z) ∈ Z₁ ∧ ∀ i ∈ M, (p i).1 ∈ Icc (-a) T

open Short (toAnchor toZero fiber lift)
include d in
lemma Free.anchor_eq (A : Schedule M) (p : V → RoughPin) (z : PhasePoint) :
    toAnchor U (anchor ∘ A.pins) p z = toAnchor U anchor (A.pins p) z := by
  unfold toAnchor comp
  exact congrArg (fun v : RoughVertexForces V (-a) T =>
    (b.B.flow b.reg.origin (v.integrable b.root)).atPhase z (anchor (A.pins p)))
    (d.indep (p:=p) (q:=A.pins p) (fun j h => (A.fixed p h).symm))

include d in
lemma Free.zero_eq (A : Schedule M) (p : V → RoughPin) (z : PhasePoint) :
    toZero U (anchor ∘ A.pins) p z = toZero U anchor (A.pins p) z := by
  unfold toZero comp
  exact congrArg (fun v : RoughVertexForces V (-a) T =>
    (b.B.flow (anchor (A.pins p)).property (v.integrable b.root)).atPhase z 0)
    (d.indep (p:=p) (q:=A.pins p) (fun j h => (A.fixed p h).symm))

include d lo hi pos in
lemma fibers (ma : Measurable anchor) (me : MeasurableSet Z₀) (mb : MeasurableSet Z)
    (cover : Covers a T A Z₀ Z₁)
    (region : ∀ p z, (p,z) ∈ Z₁ → toZero U anchor p z ∈ Z)
    (speed : ∀ z ∈ Z, ∀ p ∈ fiber U anchor Z₁ z, Bounded (lift U z) p L)
    {B₂ : ℝ≥0∞} (cost : ∀ z ∈ Z, ∀ G, MeasurableSet G →
      Carries (lift U z) A (fiber U anchor Z₁ z) G →
      Measure.pi (net ν M a T (2*L)) G ≤ B₂) :
    ((Measure.pi (gross ν M a T)).prod volume) Z₀ ≤ volume Z * B₂ := by
  have sig := sigma (ν:=ν) M a T
  apply integrate (U:=U) (ma.comp A.measurable) me mb
  · intro p z h
    rw [d.zero_eq]
    exact region _ z (cover p z h).1
  intro z t ms
  have d₁ : Free (lift U z) M := ⟨d.down,d.weak⟩
  have g : ∀ p ∈ fiber U (anchor ∘ A.pins) Z₀ z, A.pins p ∈ fiber U anchor Z₁ z ∧
      ∀ i ∈ M, (p i).1 ∈ Icc (-a) T := by
    intro p e
    obtain ⟨r,m⟩ := cover p _ e
    rw [d.anchor_eq] at r
    exact ⟨r,m⟩
  obtain ⟨G,m,r,h⟩ := transport_measure (ν:=ν) d₁ lo hi pos ms (speed z t) g
  exact h.le.trans (cost z t G m r)

end
end CoulombR12.Retiming
