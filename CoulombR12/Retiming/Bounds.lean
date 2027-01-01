import CoulombR12.Retiming.Product

/-! Comparison dynamics are invariant. Every remeasured translation belongs to a common bounded phase set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}
namespace Equivalent
include d r

lemma paths (i : V) :
    (frame U q).run q i = (frame U (A.pins p)).run (A.pins p) i :=
  (r.rows d i).trans (row_eq d A p i)

lemma start (i : V) :
    (frame U q).initial q i = (frame U (A.pins p)).initial (A.pins p) i := by
  rw [←Frame.origin,←Frame.origin,r.paths d]

lemma bound (h : (frame U (A.pins p)).Bound (A.pins p) i L) :
    (frame U q).Bound q i L := by
  intro t m
  rw [r.paths d]; exact h t m

lemma dynamics (g : Short.Dynamics U Q (A.pins p) L) : Short.Dynamics U Q q L := by
  refine ⟨fun i => r.bound d (g.1 i),?_⟩
  intro x y m
  obtain ⟨t,h,f⟩ := g.2 x y m
  refine ⟨t,h,?_⟩
  change ‖((frame U q).run q x t).1 - ((frame U q).run q y t).1‖ ≤ _
  rwa [r.paths d,r.paths d]

end Equivalent

def box (R : ℝ) : Set PhasePoint := closedBall 0 (2*R) ×ˢ closedBall 0 R

lemma box_meas (R : ℝ) : MeasurableSet (box R) :=
  measurableSet_closedBall.prod measurableSet_closedBall

lemma position (lo : a ≤ 1) (hi : T ≤ 1) (pos : 0 < L)
    (init : b.initial p x ∈ closedBall 0 L) (speed : b.Bound p x L)
    (t : Icc (-a) T) : ‖(b.run p x t).1‖ ≤ 2*L := by
  have h : ‖(b.run p x t).1 - (b.run p x 0).1‖ ≤ L*|t.val - 0| :=
    b.B.position_speed b.reg.origin (b.g.integrable x) (b.initial p x)
      speed t ⟨0,b.reg.origin⟩
  rw [Frame.origin,sub_zero] at h
  have u : |t.val| ≤ 1 := abs_le.mpr ⟨(neg_le_neg lo).trans t.property.1,t.property.2.trans hi⟩
  have w : ‖(b.initial p x).1‖ ≤ L :=
    (norm_fst_le _).trans (mem_closedBall_zero_iff.mp init)
  linarith only [w,h.trans (mul_le_of_le_one_right pos.le u),
    norm_sub_norm_le (b.run p x t).1 (b.initial p x).1]

lemma relative (lo : a ≤ 1) (hi : T ≤ 1) (pos : 0 < L) (e : b.edge x y)
    (init : ∀ i, b.initial p i ∈ closedBall 0 L) (speed : ∀ i, b.Bound p i L) :
    (p y).2 ∈ box (2*L) := by
  rw [←offset e]
  let t := tick b (p y).1
  constructor
  · apply mem_closedBall_zero_iff.mpr
    change ‖(b.run p y t).1 - (b.run p x t).1‖ ≤ _
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (position lo hi pos (init y) (speed y) t)
      (position lo hi pos (init x) (speed x) t))
  apply mem_closedBall_zero_iff.mpr
  change ‖(b.run p y t).2 - (b.run p x t).2‖ ≤ _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (speed y _ t.property) (speed x _ t.property))

end
end CoulombR12.Retiming
