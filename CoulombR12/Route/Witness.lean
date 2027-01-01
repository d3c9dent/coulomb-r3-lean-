import CoulombR12.Route.History
import CoulombR12.Route.Double

/-! Obtain the jump hypotheses from the path witness on its own prefix and the signs of the two forces. -/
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

theorem padded (u : Jump.Scale P C D N) (b : d.Trail G c₀ p x y C D R N s)
    (l : v ∈ d.inside c₀) :
    Jump.padded G.inner (Jump.margin P C (Jump.duration N) (Jump.width C N) (roughDelta N))
      (d.initial p v) := (closedBall_subset_closedBall u.margin).trans (b.initial _ l)

theorem witnessed (u : Jump.Scale P C D N) (e : d.B = Window.canonical P)
    (l : d.edge o i) (r : d.edge i j) (hi : d.free c₀ i) (hj : d.free c₀ j)
    (m : d.Trail G c₀ p j o C D R N s)
    (v : Jump.Kept T C (roughDelta N) (p i,p j))
    (f : d.g.force i = (Jump.reverse (π (p j))).g) (k : d.g.force j = (π (p j)).g)
    (pin : Jump.Admits π (p j) C (Jump.duration N) (Jump.width C N) (roughDelta N)) :
    Jump.kept G π (d.path P p o) (d.position P p o) C D R (Jump.duration N)
      (Jump.width C N) (roughDelta N) (p i,p j) := by
  have o₀ := d.inside_parent l hi
  have dp := u.rates.δpos
  have hs : (p i).1 ∈ Icc 0 T := Icc_subset_Icc dp.le (sub_le_self _ dp.le) v.first
  have ht := Jump.inside pin dp
  have hz := left_mem_Icc.mpr d.reg.origin.2
  obtain ⟨h₁,h₂,h₃,_⟩ := m.pin _ hi
  have a := fun t ht₀ => d.replay e l r p hs ht (π:=π) (j:=j) (t:=t) ht₀
  have B := m.speed i hi.1
  refine ⟨(le_mul_of_one_le_left dp.le u.cp).trans v.u,h₁.2,s,
    m.launch o o₀ o o₀ _ h₃,⟨hs.1,h₂⟩,m.interval.2,v.apart,pin,d.start_speed e l hs B,?_,?_,?_,?_⟩
  · change Jump.padded _ _ ((Jump.reverse (π (p j))).go P (p i).1 0 (d.inserted P p o i))
    rw [d.origin_first e l hs f]
    exact d.padded u m hi.1
  · change Jump.padded _ _ (Jump.output P π (p j) (p i).1 (d.inserted P p o i) 0)
    rw [← a _ hz f k,d.start_at e]
    exact d.padded u m hj.1
  · intro t i₀ b i₁
    have y := d.path_speed e (m.speed j hj.1) t i₀ b i₁
    unfold position at y
    rw [a _ i₀ f k,a _ i₁ f k] at y
    exact y
  obtain ⟨t,ht,b⟩ := m.hit
  unfold position at b
  rw [a _ (Icc_subset_Icc le_rfl m.interval.2 ht) f k] at b
  exact ⟨t,ht,b⟩

end Frame


end
end CoulombR12.Route
