import CoulombR12.Route.Integral

/-! Discrete input for a short path with one very large incident edge. Only incidences at path vertices are used. -/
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

def clearAt (H : SimpleGraph V) (x : V) := ∀ i, ¬H.Adj x i

structure Sparse (H : SimpleGraph V) (c : Sym2 V) : Prop where
  tree : ∀ {v i}, v ∈ d.inside c → H.Adj v i → d.G.Adj v i
  one : ∀ {v i x}, v ∈ d.inside c → H.Adj v i →
    x ∈ d.inside c → x ≠ v → x ≠ i → clearAt H x

theorem clear_pin (b : clearAt H i) : d.ordinary H i := fun _ t => b _ t.symm

theorem force_zero (U : Pulses d C N) (h : clearAt U.H i) (p : V → RoughPin) :
    (U.forces p).force i = 0 := by
  have j : ¬∃ y, roughChild d.G d.tree d.root U.H i y := by
    rintro ⟨y,_,_,e⟩
    exact h y e
  have k : ¬∃ y, roughChild d.G d.tree d.root U.H y i := by
    rintro ⟨y,_,_,e⟩
    exact h y e.symm
  simp only [Pulses.forces,incident,roughIncident,dite_eq_right j,ite_eq_right k]

theorem label (h : d.edge v i) : d.ordinary H i ↔ ¬H.Adj v i := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨fun g => g u,fun g _ => g⟩

theorem spare (u : d.Sparse H c') (f : d.free c' i) (g : d.free c' j)
    (e : i ≠ j) (k : ¬d.ordinary H i) : d.ordinary H j := by
  obtain ⟨h,l,w⟩ := f
  let v := treeParent d.G d.tree d.root i l
  have b : H.Adj v i := not_not.mp (fun h => k (fun _ => h))
  by_cases t : j = v
  · obtain ⟨m,r,s⟩ := g
    let z := treeParent d.G d.tree d.root j r
    have j₁ := d.increasing (x:=v) (y:=i) ⟨l,rfl⟩
    have j₂ := d.increasing (x:=z) (y:=j) ⟨r,rfl⟩
    rw [t] at j₂
    have x : z ≠ v := by intro a; rw [a] at j₂; omega
    have y : z ≠ i := by intro a; rw [a] at j₂; omega
    exact fun _ => u.one w b s x y _
  exact d.clear_pin (u.one w b g.1 t e.symm)

theorem clear_end (u : d.Sparse H c') (l : x ∈ d.inside c') (r : y ∈ d.inside c')
    (xy : x ≠ y) (b : ¬d.G.Adj x y) : clearAt H x ∨ clearAt H y := by
  by_cases t : clearAt H x
  · exact .inl t
  unfold clearAt at t
  push Not at t
  obtain ⟨v,h⟩ := t
  exact .inr (u.one l h r xy.symm (by rintro rfl; exact b (u.tree l h)))

end Frame

end
end CoulombR12.Route
