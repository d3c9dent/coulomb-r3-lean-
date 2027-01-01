import CoulombR12.Retiming.Row

/-! The row change preserves all trajectories and the reverse change restores the original pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C N : ℝ}
    {b : Frame V a T} {U : Frame.Pulses b C N}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

include d e mem agree in
theorem equivalent (p : V → RoughPin) :
    Equivalent U A B p (change U A B x y p) := by
  let q := change U A B x y p
  have off : EqualOff M p q := fixed mem
  refine ⟨off,dates U A B x y p,?_⟩
  have eq : frame U q = frame U p := congrArg b.change (d.indep off).symm
  change ∀ i, (frame U q).initial (B.pins q) i = _
  rw [eq]
  let f := frame U p
  intro i
  induction i using WellFounded.induction (measure b.depth).wf with
  | h i ih =>
    by_cases k : 0 < b.G.dist b.root i
    · by_cases v : i = y
      · subst i
        have a : f.edge x y := e
        have e₁ : B.pins q y = (B.time p y,
            f.run (A.pins p) y (B.date b p y) - f.run (A.pins p) x (B.date b p y)) := by
          rw [Schedule.pins,←B.respect _ _ (dates U A B x y p)]
          unfold q change; rw [update_self]; rfl
        change f.initial (B.pins q) y = f.initial (A.pins p) y
        have l : b.depth x < b.depth y := by have := b.increasing e; omega
        rw [enter a,e₁,run_eq f (ih x l)]
        change point f y (B.date b p y) (zero f)
          (f.run (A.pins p) x (B.date b p y) +
            (f.run (A.pins p) y (B.date b p y) - f.run (A.pins p) x (B.date b p y))) = _
        rw [add_comm,sub_add_cancel]
        exact (travel f y (zero f) (B.date b p y) (zero f) _).trans (same ..)
      let l := treeParent b.G b.tree b.root i k
      have a : f.edge l i := ⟨k,rfl⟩
      have j : b.depth l < b.depth i := by
        have z := b.increasing (show b.edge l i from a)
        omega
      change f.initial (B.pins q) i = f.initial (A.pins p) i
      rw [enter a,enter a,run_eq f (ih l j),same_pin agree v]
    exact (origin f _ i k).trans (origin f _ i k).symm

include d e mem agree in
theorem restore (p : V → RoughPin) :
    change U B A x y (change U A B x y p) = p := by
  have r := equivalent d e mem agree p
  funext i
  by_cases w : i = y
  · subst i
    rw [change,update_self,replacement,r.rows d y,r.rows d x,←r.dates y,
      Schedule.date,←A.respect _ _ r.dates]
    exact Prod.ext rfl (offset (b:=frame U p) e (A.pins p))
  rw [away w,away w]

end
end CoulombR12.Retiming
