import CoulombR12.Route.Lopsided

/-! Select the branch and the two coordinates using only the rooted tree, chord and incident hard graph. -/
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

theorem choose (u : d.Sparse H s(x,y)) (xy : x ≠ y) (b : ¬d.G.Adj x y) :
    d.choice H s(x,y) x y ∨ d.choice H s(x,y) y x := by
  obtain ⟨l,r,k,e⟩ := d.rows xy b
  by_cases n : l.n = 0
  · exact .inr (d.one_sided u r l (by omega) e.symm n)
  by_cases m : r.n = 0
  · exact .inl (d.one_sided u l r k e m)
  by_cases z : 2 ≤ r.n
  · by_cases t : d.Pairing H s(x,y) y x
    · exact .inr (.inl t)
    exact .inl (d.lopsided u l r (by omega) z t)
  by_cases g : 2 ≤ l.n
  · by_cases t : d.Pairing H s(x,y) x y
    · exact .inl (.inl t)
    exact .inr (d.lopsided u r l (by omega) g t)
  rcases d.clear_end u l.last_in r.last_in xy b with f|f
  · exact .inl (d.two_singles u l r e (by omega) (by omega) f)
  exact .inr (d.two_singles u r l e.symm (by omega) (by omega) f)

end Frame

end
end CoulombR12.Route
