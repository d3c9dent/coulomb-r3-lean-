import CoulombR12.Route.Flow

/-! Allow a single frozen middle translation between the two varied ordinary pins. Adjacent pins use a zero translation at the first pin time. -/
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


def via (i w : V) := i = w ∨ d.edge i w

theorem between (h : d.via i w) : d.depth i ≤ d.depth w := by
  rcases h with rfl|h
  · exact le_rfl
  exact Nat.le_of_succ_le (d.increasing h).le

theorem bridge (p : V → RoughPin) (h : d.via i w) (l : d.edge w j) (hs : s ∈ Icc (-a) T) :
    ∃ b, ∃ hb : b ∈ Icc (-a) T, ∃ y : PhasePoint, ∀ e, ∀ t ∈ Icc (-a) T,
      d.run (replace i j p e) w t =
        (d.B.flow hb (d.g.integrable w)).atPhase (d.run (replace i j p e) i b + y) t := by
  rcases h with rfl|h
  · refine ⟨s,hs,0,?_⟩
    intro e t ht
    rw [add_zero]
    exact (d.B.flow_restart d.reg.origin hs ht (d.g.integrable i) _).symm
  have w₁ := d.increasing h
  have w₂ := d.increasing l
  have wi : w ≠ i := by rintro rfl; omega
  have wj : w ≠ j := by rintro rfl; omega
  let b := d.g.pin d.reg.origin i w (p w)
  refine ⟨b.time,b.time_mem,b.offset,?_⟩
  intro e t ht
  obtain ⟨hw,rfl⟩ := h
  have g := roughArrayForest_child_at d.G d.tree d.root d.g d.B d.reg.origin
    (replace (treeParent d.G d.tree d.root w hw) j p e) d.α hw ht
  dsimp only at g
  rw [other wi wj] at g
  exact g

theorem predecessor (p : V → RoughPin) (e : RoughPin × RoughPin)
    (h : d.edge v i) (l : d.via i w) (k : d.edge w j) :
    d.run (replace i j p e) v = d.run p v := by
  have u := d.increasing h
  have c := d.between l
  have n := d.increasing k
  exact d.unchanged p e (fun a => by have := d.shallow a; omega)
    (fun a => by have := d.shallow a; omega)

end Frame

end
end CoulombR12.Route
