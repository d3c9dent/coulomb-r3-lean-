import CoulombR12.ShortFlow.Variation

/-! Transport from a measured translation back to the common time. The phase difference error scales with |t−s| L. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortFlow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {i j : R3}

def width (F : FlowData a T) (C : ℝ) := C + gain F*C^2
def rate (F : FlowData a T) (C : ℝ) := 2*F.M*width F C*gain F

lemma width_pos (F : FlowData a T) (cp : 1 ≤ C) : 0 < width F C := by
  have h := gp F
  have p := zero_lt_one.trans_le cp
  unfold width
  positivity

lemma rate_nn (F : FlowData a T) (cp : 1 ≤ C) : 0 ≤ rate F C := by
  have h := gp F
  have k := width_pos F cp
  have m : 0 ≤ F.M := F.pos
  unfold rate
  positivity

structure Sizes (C p q : ℝ) : Prop where
  cp : 1 ≤ C
  pp : 0 < p
  qp : 0 < q
  shape : p ≤ C*q
  cap : q ≤ C

structure Step (F : FlowData a T) (C p q s t L : ℝ) : Prop extends Sizes C p q where
  hs : s ∈ Icc (-a) T
  ht : t ∈ Icc (-a) T
  space : p ≤ L
  delay : |t-s| *q ≤ L

lemma Sizes.norm (h : Sizes C p q) (l : x ∈ box (C*p) (C*q)) :
    ‖x‖ ≤ C^2*q := by
  have n := zero_le_one.trans h.cp
  rw [Prod.norm_def,sq,mul_assoc]
  have j := box_mem.mp l
  exact max_le (j.1.trans (mul_le_mul_of_nonneg_left h.shape n))
    (j.2.trans (le_mul_of_one_le_left (mul_nonneg n h.qp.le) h.cp))

lemma Step.control (h : Step F C p q s t L)
    (l : path F x y s ∈ box (C*p) (C*q)) (hr : r ∈ uIcc s t) :
    ‖(path F x y r).1‖ ≤ width F C*L := by
  have hr₁ := uIcc_subset_Icc h.hs h.ht hr
  have w := travel F h.hs hr₁ x y
  rw [←path_eq F h.hs,←path_eq F hr₁] at w
  have c₀ := zero_lt_one.trans_le h.cp
  have d := Local.length_le hr
  have m := gp F
  have qp := h.qp
  have a := h.toSizes.norm l
  have i := (box_mem.mp l).1.trans (mul_le_mul_of_nonneg_left h.space c₀.le)
  calc
    _ ≤ ‖(path F x y r).1-(path F x y s).1‖ + ‖(path F x y s).1‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ gain F * (C^2*q)*|t-s| + C*L := add_le_add (w.trans (by gcongr)) i
    _ = gain F*C^2*(|t-s| *q) + C*L := by ring
    _ ≤ gain F*C^2*L + C*L := by gcongr;exact h.delay
    _ = _ := by unfold width;ring

lemma Step.conjugate (h : Step F C p q s t L) (small : (1+F.M)*|t-s| ≤ 1/2)
    (l : coast F s x - coast F s y ∈ box (C*p) (C*q))
    (same : coast F s x-coast F s y = coast F s z-coast F s w) :
    ‖(coast F t x-coast F t z)-(coast F t y-coast F t w)‖ ≤
      rate F C * |t-s| * L * ‖coast F t y - coast F t w‖ := by
  rw [←path_eq F h.hs] at l
  rw [←path_eq F h.hs,←path_eq F h.hs] at same
  have j (r : ℝ) (hr : r ∈ uIcc s t) :
      ‖path F y w r‖ ≤ gain F * ‖coast F t y - coast F t w‖ := by
    have e := uIcc_subset_Icc h.hs h.ht hr
    rw [path_eq F e]
    exact travel_bound F h.ht e y w
  have i := accumulate F h.hs h.ht (x:=x) (z:=z)
    (show four F x y z w s = 0 from sub_eq_zero.mpr same) small (fun _ r => h.control l r) j
  rw [four,path_eq F h.ht,path_eq F h.ht,sub_sub_sub_comm] at i
  exact i.trans_eq (by unfold rate;ring)

end
end CoulombR12.ShortFlow
