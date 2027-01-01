import CoulombR12.Route.Vary

/-! The ordinary then hard two-edge path, with arbitrary pins outside the path held fixed, on the original product. -/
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

theorem jump_path (u : d.Change P g π o i j) (b : Jump.Fits P a C D R L K r₀ N)
    (comp : Jump.Compatible G N) (big : 1 ≤ K)
    (size : chordCycleLen d.G c₀ ≤ 300) (hi : d.free c₀ i) (hj : d.free c₀ j)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (l : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (i₀ : Jump.invariant (roughInteriorLaw (roughDelta N) T (ν j)))
    (f : Measurable (fun e : RoughPin × ℝ => (π e.1).g e.2))
    (me : MeasurableSet E) (t : ∀ p ∈ E, d.recorded G g c₀ p j o C D R N)
    (ad : ∀ p ∈ E, Jump.Kept T C (roughDelta N) (p i,p j) →
      Jump.Admits π (p j) C (Jump.duration N) (Jump.width C N) (roughDelta N)) :
    d.price ν c₀ E N := by
  obtain ⟨v,pay⟩ := b.2 G comp
  intro fixed
  refine le_trans (section_pair hi hj u.ne me (one_le_ofReal big) m₀ (d.free_size _ size)
    ?_ fixed) pay
  intro p
  rcases (replace i j p ⁻¹' E).eq_empty_or_nonempty with z|z
  · rw [z,measure_empty]
    exact bot_le
  obtain ⟨e,w⟩ := z
  have j₀ := d.reg.origin.1.trans d.reg.origin.2
  have y := d.stem_speed u hi (t (replace i j p e) w)
  have X := (d.change (g p)).path_cont P p o
  refine Jump.pair_cost v j₀ l r (m₀ i) (m₀ j) i₀ f X X.fst y (restricted i j p me) ?_ ?_
  · intro z b
    obtain ⟨s,h⟩ := t (replace i j p z) b
    have y := h.pin i hi
    have g := h.pin j hj
    rw [left] at y
    rw [right u.ne] at g
    exact ⟨y.2.2.2,y.1.1.2,g.2.2.2,g.1.1.2⟩
  intro z h k
  have x := ad (replace i j p z) h
  rw [left,right u.ne] at x
  exact d.varying u b.1 hi hj (t _ h) k (x k)

end Frame


end
end CoulombR12.Route
