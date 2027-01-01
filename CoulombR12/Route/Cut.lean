import CoulombR12.Route.Middle

/-! Identify the actual zero phase of the second child with the two-velocity cut. In particular the intermediate and exit accelerations are left untouched. -/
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


theorem cut (p : V → RoughPin) (h : d.edge v i) (l : d.via i w) (r : d.edge w j)
    (X : PhasePoint) (hs : s ∈ Icc (-a) T) :
    ∃ k : RoughActualCut d.B (-a) T, ∀ t (ht : t ∈ Icc (-a) T) (Z : PhasePoint),
      k.cut ht Z = d.initial (replace i j p (Branch.make X s (t,Z))) j := by
  have m := d.between l
  have n := d.increasing r
  have ne : i ≠ j := by rintro rfl; omega
  obtain ⟨b,hb,u,f⟩ := d.bridge p l r hs
  let k : RoughActualCut d.B (-a) T :=
    ⟨s,hs,((d.run p v s).1+X.1,(d.run p v s).2),b,hb,u,
      d.g.force i,d.g.integrable i,d.g.force w,d.g.integrable w,X.2,d.g.force j,d.g.integrable j⟩
  refine ⟨k,?_⟩
  intro t ht Z
  let e := Branch.make X s (t,Z)
  let q := replace i j p e
  have hi : q i = (s,X.1,Z.1) := left i j p e
  have hj : q j = (t,X.2,Z.2) := right ne p e
  have g : k.bridgePhase Z.1 = d.run q i b + u := by
    rw [d.fly h hs hb hi]
    have a₀ : d.run q v = d.run p v := d.predecessor p e h l r
    rw [a₀]
    rfl
  have hw : k.parent Z.1 t = d.run q w t := by
    unfold RoughActualCut.parent
    rw [g]
    exact (f e t ht).symm
  change _ = d.initial q j
  rw [←d.origin q j,d.fly r ht d.reg.origin hj]
  unfold RoughActualCut.cut RoughActualCut.secondPhase
  rw [hw]
  rfl

end Frame

end
end CoulombR12.Route
