import CoulombR12.Route.Steps

/-! Geometric dichotomy on a path with all incident forces suppressed. Select two pins before looking at numerical pin values. -/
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

namespace Frame
variable (d : Frame V a T)

variable {c : Sym2 V} {k l m : ℕ} {H : SimpleGraph V}

def same (c : Sym2 V) (x y : V) :=
  ∃ i j, d.free c i ∧ d.free c j ∧ d.Chain i j x y

def across (c : Sym2 V) (x y : V) :=
  d.free c x ∧ d.free c y ∧ ∃ v ∈ d.inside c, d.Split v v x y

theorem first_two (r : d.Row c x y) (h : 2 ≤ r.n) : d.same c x y :=
  ⟨_,_,r.available (k:=0) (by omega),r.available (k:=1) (by omega),r.two (k:=0) h⟩

theorem select (xy : x ≠ y) (b : ¬d.G.Adj x y) :
    d.same s(x,y) x y ∨ d.same s(x,y) y x ∨ d.across s(x,y) x y := by
  obtain ⟨l,r,k,u⟩ := d.rows xy b
  by_cases p : 2 ≤ l.n
  · exact .inl (d.first_two l p)
  by_cases q : 2 ≤ r.n
  · exact .inr (.inl (d.first_two r q))
  obtain ⟨f,i,a₁⟩ := l.single (by omega)
  obtain ⟨g,j,a₂⟩ := r.single (by omega)
  rw [←u] at g
  exact .inr (.inr ⟨i,j,_,l.mem 0 (Nat.zero_le _),f,g,a₁,a₂⟩)

theorem ends (xy : x ≠ y) (b : ¬d.G.Adj x y) :
    x ∈ d.inside s(x,y) ∧ y ∈ d.inside s(x,y) := by
  obtain ⟨l,r,_⟩ := d.rows xy b
  exact ⟨l.last_in,r.last_in⟩

end Frame

end
end CoulombR12.Route
