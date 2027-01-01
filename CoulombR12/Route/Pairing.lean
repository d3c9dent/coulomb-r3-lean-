import CoulombR12.Route.Sparse

/-! Three edges on a branch always supply two usable translations. The two-edge exceptions keep the exact order at the fork. -/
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

def Pairing (H : SimpleGraph V) (c : Sym2 V) (x y : V) :=
  ∃ i j, d.free c i ∧ d.free c j ∧ d.ordinary H i ∧ d.ordinary H j ∧ d.Chain i j x y

structure Doublet (H : SimpleGraph V) (c : Sym2 V) (o i x y : V) : Prop where
  first : d.edge o i
  second : d.edge i x
  inner : d.free c i
  tip : d.free c x
  outside : ¬d.under i y
  tipOff : ¬d.under x y
  kind : (H.Adj o i ∧ d.ordinary H x) ∨ (d.ordinary H i ∧ H.Adj i x)

variable {d : Frame V a T}

namespace Row
variable (r : d.Row c' x y)

theorem triple (u : d.Sparse H c') (a : 3 ≤ r.n) : d.Pairing H c' x y := by
  have f := r.available (k:=0) (by omega)
  have g := r.available (k:=1) (by omega)
  have h := r.available (k:=2) (by omega)
  have b : d.depth (r.atV 1) + 1 = d.depth (r.atV 2) := d.increasing (r.down 1 (by omega))
  have c : d.depth (r.atV 2) + 1 = d.depth (r.atV 3) := d.increasing (r.down 2 (by omega))
  have ne₁ : r.atV 1 ≠ r.atV 2 := by intro e; rw [e] at b; omega
  have ne₂ : r.atV 1 ≠ r.atV 3 := by intro e; rw [e] at b; omega
  have ne₃ : r.atV 2 ≠ r.atV 3 := by intro e; rw [e] at c; omega
  by_cases p : d.ordinary H (r.atV 1)
  · by_cases q : d.ordinary H (r.atV 2)
    · exact ⟨_,_,f,g,p,q,r.two (k:=0) (by omega)⟩
    exact ⟨_,_,f,h,p,d.spare u g h ne₃ q,r.three (k:=0) (by omega)⟩
  exact ⟨_,_,g,h,d.spare u f g ne₁ p,d.spare u f h ne₂ p,r.two (k:=1) (by omega)⟩

theorem doublet (u : d.Sparse H c') (a : 2 ≤ r.n) (q : ¬d.Pairing H c' x y) :
    ∃ i, d.Doublet H c' (r.atV 0) i x y := by
  have n : r.n = 2 := by
    by_contra e
    exact q (r.triple u (by omega))
  have b := r.down 0 (by omega)
  have c : d.edge (r.atV 1) (r.atV 2) := r.down 1 (by omega)
  have f := r.available (k:=0) (by omega)
  have g := r.available (k:=1) (by omega)
  have h := d.increasing c
  have ne : r.atV 1 ≠ r.atV 2 := by intro e; rw [e] at h; omega
  have o : (H.Adj (r.atV 0) (r.atV 1) ∧ d.ordinary H (r.atV 2)) ∨
      (d.ordinary H (r.atV 1) ∧ H.Adj (r.atV 1) (r.atV 2)) := by
    by_cases p : d.ordinary H (r.atV 1)
    · exact .inr ⟨p,by
        by_contra e
        exact q ⟨_,_,f,g,p,(d.label c).mpr e,r.two (k:=0) (by omega)⟩⟩
    exact .inl ⟨not_not.mp (fun e => p ((d.label b).mpr e)),d.spare u f g ne p⟩
  have e : r.atV 2 = x := by rw [←n]; exact r.last
  have t : d.Doublet H c' (r.atV 0) (r.atV 1) (r.atV 2) y :=
    ⟨b,c,f,g,r.off 0 (by omega),r.off 1 (by omega),o⟩
  rw [e] at t
  exact ⟨_,t⟩

end Row
end Frame

end
end CoulombR12.Route
