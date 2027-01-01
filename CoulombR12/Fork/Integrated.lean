import CoulombR12.Fork.Meeting

/-! Fubini in the order appropriate to each of the two derivative regimes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}

theorem integral_bound (g : BadLength P C) (cn : 0 ≤ C) (f : Parent T D X) (h : Parent T D Y)
    (pp : 0 < p) (rp : 0 < r) (ru : r ≤ 1) (rn : 0 ≤ R) (dp : 0 < δ) (du : δ ≤ 1)
    (x y : R3) :
    volume (meeting P X Y x y R p r) ≤
      ENNReal.ofReal (sumCost P C D R p r δ) * ENNReal.ofReal T := by
  have a := (meeting_closed P f.cont h.cont x y R p r).measurableSet
  rw [← ordered.measure_preimage a.nullMeasurableSet,Measure.volume_eq_prod,
    show ENNReal.ofReal T = volume (Icc (0:ℝ) T) by rw [Real.volume_Icc,sub_zero] ]
  refine rows (ordered.measurable a) measurableSet_Icc (fun _ v => v.1.1.1) ?_
  intro b j
  exact sum_bound g cn h j pp rp ru rn dp du
    ((ordered.measurable a).preimage (measurable_const.prodMk measurable_id))
    (fun _ m => aims_of m)

def speed (P : Density T) (D R : ℝ) := D+R+P.M*T
def widen (P : Density T) (D R : ℝ) := 1 + 2 * speed P D R

theorem nonnegative (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) (rn : 0 ≤ R) :
    0 ≤ speed P D R :=
  add_nonneg (add_nonneg dn rn) (mul_nonneg P.m_nonneg tn)
theorem widen_pos (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) (rn : 0 ≤ R) :
    0 < widen P D R := by unfold widen; linarith [nonnegative P tn dn rn]

theorem child_dist (P : Density T) (h : Parent T D X) (a : l ∈ valid T R r)
    (i : t ∈ Icc 0 T) (j : u ∈ Icc 0 T) (x : R3) :
    dist (child P X x l u).1 (child P X x l t).1 ≤ speed P D R * |u-t| :=
  P.pos_dist a.1 i j (launch_speed h a.1 a.2.2 x 0)

theorem keep (f : Parent T D X) (h : Parent T D Y) (rn : 0 ≤ R)
    (m : (e,t) ∈ meeting P X Y x y R p r) (j : u ∈ Icc 0 T) (a : |u-t| ≤ p) :
    (e,u) ∈ meeting P X Y x y R (widen P D R*p) r := by
  obtain ⟨l,i,b⟩ := m
  have w := mul_le_mul_of_nonneg_left a (nonnegative P (j.1.trans j.2) f.nn rn)
  have g := (child_dist P f l.1 i j x).trans w
  have v := (child_dist P h l.2 i j y).trans w
  refine ⟨l,j,?_⟩
  change dist (child P X x e.1 u).1 (child P Y y e.2 u).1 ≤ _
  refine (dist_triangle _ (child P X x e.1 t).1 _).trans ((add_le_add g
    ((dist_triangle_right _ _ (child P Y y e.2 t).1).trans (add_le_add b v))).trans_eq ?_)
  unfold widen
  ring

end
end CoulombR12.Fork
