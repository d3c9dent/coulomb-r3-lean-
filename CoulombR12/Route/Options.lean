import CoulombR12.Route.Pairing

/-! Exact discrete choices for the integrated estimates. A remaining hard edge can point in either direction between the parent and the opposite endpoint. -/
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

def lastHard (H : SimpleGraph V) (v y j : V) :=
  (j = y ∧ d.edge v y ∧ H.Adj v y) ∨ (j = v ∧ d.edge y v ∧ H.Adj y v)

structure Terminal (H : SimpleGraph V) (c : Sym2 V) (v i j y : V) : Prop where
  edge : d.edge v i
  tip : d.free c i
  other : d.free c j
  diff : i ≠ j
  inside : y ∈ d.inside c
  outside : ¬d.under i y
  clear : clearAt H i
  rest : (∃ w, d.Split v w i j ∧ d.via j y ∧ d.ordinary H j) ∨ d.lastHard H v y j

def choice (H : SimpleGraph V) (c : Sym2 V) (x y : V) :=
  d.Pairing H c x y ∨
  (∃ i, d.edge y i ∧ d.edge i x ∧ d.free c i ∧ d.free c x ∧ d.ordinary H i ∧ H.Adj i x) ∨
  ∃ v j, d.Terminal H c v x j y

theorem one_sided (u : d.Sparse H c') (l : d.Row c' x y) (r : d.Row c' y x)
    (z : 2 ≤ l.n+r.n) (h : l.atV 0 = r.atV 0) (e : r.n = 0) :
    d.choice H c' x y := by
  by_cases b : d.Pairing H c' x y
  · exact .inl b
  obtain ⟨i,g⟩ := l.doublet u (by omega) b
  have a : l.atV 0 = y := h.trans (by rw [←e]; exact r.last)
  rw [a] at g
  rcases g.kind with ⟨k,_⟩|⟨t,k⟩
  · have h₁ := d.increasing g.first
    have h₂ := d.increasing g.second
    have f : x ≠ i := by rintro rfl; omega
    have m : x ≠ y := by rintro rfl; omega
    have w := u.one r.last_in k g.tip.1 m f
    exact .inr (.inr ⟨i,i,g.second,g.tip,g.inner,f,r.last_in,g.tipOff,w,.inr
      (.inr ⟨rfl,g.first,k⟩)⟩)
  exact .inr (.inl ⟨i,g.first,g.second,g.inner,g.tip,t,k⟩)

theorem two_singles (_u : d.Sparse H c') (l : d.Row c' x y) (r : d.Row c' y x)
    (h : l.atV 0 = r.atV 0) (p : l.n = 1) (q : r.n = 1) (f : clearAt H x) :
    d.choice H c' x y := by
  obtain ⟨a,b,c⟩ := l.single p
  obtain ⟨m,e,g⟩ := r.single q
  rw [←h] at m
  have k : d.Split (l.atV 0) (l.atV 0) x y := ⟨a,m,c,g⟩
  refine .inr (.inr ⟨_,_,a,b,e,d.different k,r.last_in,c,f,?_⟩)
  by_cases z : H.Adj (l.atV 0) y
  · exact .inr (.inl ⟨rfl,m,z⟩)
  exact .inl ⟨_,k,.inl rfl,(d.label m).mpr z⟩

end Frame

end
end CoulombR12.Route
