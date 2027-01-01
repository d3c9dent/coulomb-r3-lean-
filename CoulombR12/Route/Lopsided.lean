import CoulombR12.Route.Options

/-! If a branch has two edges, either a pair is available or the other branch is clear of all hard forces. -/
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

theorem double_clear (u : d.Sparse H c') (g : d.Doublet H c' o j y x)
    (hx : v ∈ d.inside c') (m : ¬d.under v y) : clearAt H v := by
  have y₀ : d.under y y := (treePath d.G d.tree d.root y).end_mem_support
  have j₀ : d.under j y := d.off (treePath d.G d.tree d.root j).end_mem_support g.second
  have o₀ : d.under o y :=
    d.off (d.off (treePath d.G d.tree d.root o).end_mem_support g.first) g.second
  have a₁ : v ≠ y := by rintro rfl; exact m y₀
  have a₂ : v ≠ j := by rintro rfl; exact m j₀
  have a₃ : v ≠ o := by rintro rfl; exact m o₀
  rcases g.kind with ⟨l,_⟩|⟨_,r⟩
  · exact u.one g.inner.1 l.symm hx a₂ a₃
  exact u.one g.inner.1 r hx a₂ a₁

theorem lopsided (u : d.Sparse H c') (l : d.Row c' x y) (r : d.Row c' y x)
    (p : 0 < l.n) (q : 2 ≤ r.n) (b : ¬d.Pairing H c' y x) : d.choice H c' x y := by
  obtain ⟨j,g⟩ := r.doublet u q b
  have m (k : ℕ) (t : k < l.n) : clearAt H (l.atV (k+1)) :=
    d.double_clear u g (l.mem _ t) (l.off k t)
  by_cases s : 2 ≤ l.n
  · exact .inl ⟨_,_,l.available p,l.available (k:=1) s,d.clear_pin (m 0 p),
      d.clear_pin (m 1 s),l.two (k:=0) s⟩
  have z : l.n = 1 := by omega
  obtain ⟨a,f,c⟩ := l.single z
  have h := d.double_clear u g f.1 c
  refine .inr (.inr ?_)
  rcases g.kind with ⟨_,k⟩|⟨k,_⟩
  · have d₁ : d.Split (l.atV 0) j x y := ⟨a,g.second,c,g.tipOff⟩
    exact ⟨_,_,a,f,g.tip,d.different d₁,r.last_in,c,h,.inl ⟨j,d₁,.inl rfl,k⟩⟩
  have d₁ : d.Split (l.atV 0) (r.atV 0) x j := ⟨a,g.first,fun o => c (d.off o g.second),g.outside⟩
  exact ⟨_,_,a,f,g.inner,d.different d₁,r.last_in,c,h,.inl ⟨_,d₁,.inr g.second,k⟩⟩

end Frame

end
end CoulombR12.Route
