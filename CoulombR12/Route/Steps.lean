import CoulombR12.Route.Rows

/-! Each outward edge is an original free path pin. Choose either consecutive ordinary edges or a pair separated by exactly one fixed jump. -/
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
variable {d : Frame V a T}

variable {c : Sym2 V} {k l m : ℕ} {H : SimpleGraph V}

namespace Row
variable (l₀ : d.Row c x y)

theorem reach (u : k ≤ m) (h : m ≤ l₀.n) : d.below (l₀.atV k) (l₀.atV m) := by
  induction m, u using Nat.le_induction with
  | base => exact .refl
  | succ m _ ih => exact .tail (ih (by omega)) (l₀.down m h)

theorem above (h : k ≤ l₀.n) : d.below (l₀.atV k) x := by
  have u := l₀.reach h le_rfl
  rwa [l₀.last] at u

theorem start (h : k ≤ l₀.n) : d.under (l₀.atV k) x := by
  have u := l₀.above h
  have inc (v w : V) (b : d.below v w) : d.under v w := by
    induction b with
    | refl => exact (treePath d.G d.tree d.root v).end_mem_support
    | tail _ e ih => exact d.off ih e
  exact inc _ _ u

theorem available (h : k < l₀.n) : d.free c (l₀.atV (k+1)) := by
  obtain ⟨t,p⟩ := l₀.down k h
  exact ⟨l₀.mem _ h,t,by rw [p]; exact l₀.mem k h.le⟩

theorem two (h : k+1 < l₀.n) :
    d.Chain (l₀.atV (k+1)) (l₀.atV (k+2)) x y :=
  ⟨⟨_,_,l₀.down k (by omega),.inl rfl,l₀.down (k+1) h⟩,
    l₀.above h,l₀.off k (by omega),l₀.off (k+1) h⟩

theorem three (h : k+2 < l₀.n) :
    d.Chain (l₀.atV (k+1)) (l₀.atV (k+3)) x y :=
  ⟨⟨_,_,l₀.down k (by omega),.inr (l₀.down (k+1) (by omega)),l₀.down (k+2) h⟩,
    l₀.above h,l₀.off k (by omega),l₀.off (k+2) h⟩

include l₀ in
theorem last_in : x ∈ d.inside c := by have h := l₀.mem _ le_rfl; rwa [l₀.last] at h

theorem single (h : l₀.n = 1) : d.edge (l₀.atV 0) x ∧ d.free c x ∧ ¬d.under x y := by
  have e : l₀.atV 1 = x := by rw [←h]; exact l₀.last
  have t : d.edge (l₀.atV 0) (l₀.atV 1) ∧ d.free c (l₀.atV 1) ∧ ¬d.under (l₀.atV 1) y :=
    ⟨l₀.down 0 (by omega),l₀.available (k:=0) (by omega),l₀.off 0 (by omega)⟩
  rwa [e] at t

end Row
end Frame

end
end CoulombR12.Route
