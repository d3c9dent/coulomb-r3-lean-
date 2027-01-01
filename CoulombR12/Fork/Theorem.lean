import CoulombR12.Fork.Powers

/-! R12, launch:fork. Both parent paths are arbitrary and can agree. The estimate is uniform in the two spatial shifts and in all observation prefixes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 6000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}


theorem estimate (g : BadLength P C) (cn : 0 ≤ C) (f : Parent T D X) (h : Parent T D Y)
    (rp : 0 < r) (ru : r ≤ 1) (pt : r^100 ≤ T) (j : 0 < R) (x y : R3) :
    ((law T R).prod (law T R)) (hit P X Y x y R (r^100) 0) ≤
      ENNReal.ofReal (constant P C D R * r) := by
  have pp : 0 < r^100 := by positivity
  have tn := pp.le.trans pt
  have u := Fork.cost (p:=r^100) (δ:=r^10) (r:=r) (R:=R) g cn f h pp pt rp ru j.le (pow_pos rp 10) (pow_le_one₀ rp.le ru) x y
  refine ((trim tn P f.cont h.cont x y (r^100) j rp).trans
    (add_le_add le_rfl (mul_le_mul_right u _))).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity), ←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (bill_nn tn _ _) ?_]
  · exact ENNReal.ofReal_le_ofReal (powers P tn cn f.nn j.le rp ru)
  have w := mul_pos (widen_pos P tn f.nn j.le) pp
  have := sum_nn P tn cn f.nn j.le w.le (pow_pos rp 10).le r
  unfold total
  positivity

lemma root (pp : 0 < p) (pu : p ≤ 1) :
    0 < p^(0.01:ℝ) ∧ p^(0.01:ℝ) ≤ 1 ∧ (p^(0.01:ℝ))^100 = p := by
  refine ⟨by positivity,Real.rpow_le_one pp.le pu (by norm_num),?_⟩
  rw [←Real.rpow_natCast,←Real.rpow_mul pp.le]
  norm_num

theorem launch_fork (P : Density T) (tp : 0 < T) (dn : 0 ≤ D) (j : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃X Y⦄, Parent T D X → Parent T D Y → ∀ x y : R3, ∀ p : ℝ,
      0 < p → p ≤ 1 → p ≤ T →
      ((law T R).prod (law T R)) (hit P X Y x y R p 0) ≤ ENNReal.ofReal (K * p^(0.01:ℝ)) := by
  obtain ⟨C,c,g⟩ := bad_length P tp.le
  refine ⟨_,constant_pos P tp.le c.le dn j.le,?_⟩
  intro X Y f h x y p pp pu pt
  obtain ⟨rp,ru,eq⟩ := root pp pu
  have b := estimate g c.le f h rp ru (eq.le.trans pt) j x y
  rwa [eq] at b


end
end CoulombR12.Fork
