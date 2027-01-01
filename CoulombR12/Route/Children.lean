import CoulombR12.Route.Positive
import CoulombR12.Route.Admit

/-! A free terminal edge of the actual comparison tree is a translated launch, also when the launch date is later than the witness date. -/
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

open Returns
attribute [local irreducible] Density.move Force.go
variable {P : Density T}

theorem direct (h : d.B = Window.canonical P)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (Z : PhasePoint)
    {g : ℝ → R3} (k : IntegrableOn g (Icc (-a) T)) (f : g = 0) :
    (d.B.flow (show s ∈ Icc (-a) T from ⟨d.reg.origin.1.trans hs.1,hs.2⟩) k).atPhase Z t =
      P.move s t Z := by
  subst g
  rw [d.restrict_flow k integrableOn_zero hs ht,h]
  exact (P.move_eq hs ht Z).symm

theorem free_at (h : d.B = Window.canonical P) (e : d.edge v x) (f : d.g.force x = 0)
    (s₀ : (p x).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    d.run p x t = Fork.child P (d.run p v) (p x).2.1 (Fork.launch (p x)) t := by
  have hs : (p x).1 ∈ Icc (-a) T := ⟨d.reg.origin.1.trans s₀.1,s₀.2⟩
  have u : t ∈ Icc (-a) T := ⟨d.reg.origin.1.trans ht.1,ht.2⟩
  rw [d.fly (p:=p) (l:=(p x).2.1) (r:=(p x).2.2) e hs u rfl,
    d.direct h s₀ ht _ _ f]
  unfold Fork.child Fork.base Fork.launch
  dsimp only
  congr 1; exact Prod.ext (add_zero _).symm rfl

theorem off (h : d.under i v) (l : d.edge v x) : d.under i x := by
  obtain ⟨k,rfl⟩ := l
  exact rough_parent_path_subset d.G d.tree k h

theorem lift (h : d.B = Window.canonical P) (e : d.edge v x) (f : d.g.force x = 0)
    (hs : (p x).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (j : d.run p v = d.run q v) :
    d.run p x t = Fork.child P (d.path P q v) (p x).2.1 (Fork.launch (p x)) t := by
  rw [d.free_at h e f hs ht,j]
  unfold Fork.child Fork.base Fork.launch
  dsimp only
  rw [d.path_eq h q v hs]

end Frame

end
end CoulombR12.Route
