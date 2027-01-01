import CoulombR12.Route.Cut
import CoulombR12.Route.End

/-! The hypothesis for the analytic branch estimate follows from the actual endpoint hit on the original array. The pair may be adjacent or have a fixed intervening edge. -/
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


structure Chain (i j x y : V) : Prop where
  two : ∃ v w, d.edge v i ∧ d.via i w ∧ d.edge w j
  tail : d.below j x
  before : ¬ d.under i y
  after : ¬ d.under j y

theorem distinct (h : d.Chain i j x y) : i ≠ j := by
  obtain ⟨_,w,_,l,r⟩ := h.two
  have m := d.between l
  have n := d.increasing r
  rintro rfl
  omega

def valid (a T R : ℝ) (e : RoughPin) := e.1 ∈ Icc (-a) T ∧ ‖e.2.2‖ ≤ R

theorem admits (p : V → RoughPin) {U : Set (RoughPin × RoughPin)}
    (h : d.Chain i j x y) (ne : U.Nonempty)
    (b : ∀ e ∈ U, valid a T R e.1 ∧ valid a T R e.2 ∧ d.Meet (replace i j p e) x y D η) :
    Branch.Admits d.B a T D R η U := by
  obtain ⟨v,w,l,m,n⟩ := h.two
  obtain ⟨e,e₁⟩ := ne
  have c := (d.between m).trans (Nat.le_of_succ_le (d.increasing n).le)
  obtain ⟨F,u⟩ := d.ending p h.tail c h.before h.after ⟨e,(b e e₁).2.2⟩
  refine ⟨fun a ha => ⟨(b a ha).1.1,(b a ha).2.1.1,(b a ha).1.2⟩,?_⟩
  intro X s hs
  obtain ⟨k,g⟩ := d.cut p l m n X hs
  refine ⟨k,fun t ht => ⟨F,?_⟩⟩
  intro Z z
  rw [g]
  exact u _ (b _ z).2.2

end Frame

end
end CoulombR12.Route
