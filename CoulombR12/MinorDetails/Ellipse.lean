import CoulombR12.MinorDetails.Area
import CoulombR12.MinorDetails.Settings

/-! The thin cell lies in the inverse image of a box of side O(p), of area O(p^(2-c-κ)). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MinorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist card_grid)
open SharpMinor (Model)
variable {T R M p c₁ c₂ η U A D W ε x y r s a t b k : ℝ}
  {F G j₀ y₀ : ℝ × ℝ → R3} {f g : R3 →L[ℝ] ℝ} {E : Set (ℝ × ℝ)} {j v : R3}
set_option synthInstance.maxSize 8192

structure Slice (M c₁ c₂ p : ℝ) (F G j₀ y₀ : ℝ × ℝ → R3)
    (f g : R3 →L[ℝ] ℝ) (E : Set (ℝ × ℝ)) : Prop where
  model : Model M p F G j₀ y₀ E
  fn : ‖f‖ ≤ 1
  gn : ‖g‖ ≤ 1
  first : ∀ z ∈ E, c₂*p^(0.001:ℝ) ≤ |f (j₀ z)|
  second : ∀ z ∈ E, c₁*p^(0.431:ℝ) ≤ |f (j₀ z)*g (y₀ z) - f (y₀ z)*g (j₀ z)|

theorem Slice.linear (e : Slice M c₁ c₂ p F G j₀ y₀ f g E) (h : Ready M c₁ c₂ η p)
    (z : (r,s) ∈ E) (w : (a,t) ∈ E) (ux : |t-s| ≤ η*p^(0.001:ℝ)) (uy : |a-r| ≤ p^(0.433:ℝ)) :
    ‖(t-s) • j₀ (r,s) + (a-r) • y₀ (r,s)‖ ≤ 4*M*p := by
  have d := (on_strip h.mn h.cp' h.pp h.pu h.sm h.decay h.mesh e.model z w
    e.fn (e.first _ z) ux uy).2.2
  have b := e.model.size _ _ z
  have c := cofactor b.1 b.2 e.fn e.gn (e.second _ z) (t-s) (a-r)
  have pp := h.pp
  have en : 0 ≤ slope M c₂ p := by
    have := width_pos h.mn h.cp'
    unfold slope
    positivity
  exact absorb h.mn (mul_pos h.cp (by positivity)) (norm_nonneg _) en h.small c d

def areaFee (M c₁ p : ℝ) := (2*(4*M*p))^2 / (c₁*p^(0.431:ℝ))

theorem Slice.ellipse (e : Slice M c₁ c₂ p F G j₀ y₀ f g E) (h : Ready M c₁ c₂ η p)
    {S : Set (ℝ × ℝ)} (sub : S ⊆ E)
    (mesh : ∀ z ∈ S, ∀ w ∈ S, |w.2-z.2| ≤ η*p^(0.001:ℝ) ∧ |w.1-z.1| ≤ p^(0.433:ℝ)) :
    volume S ≤ ENNReal.ofReal (areaFee M c₁ p) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨⟨r,s⟩,z⟩
  · simp
  have pp := h.pp
  have mn := h.mn
  let H := jac (j₀ (r,s)) (y₀ (r,s)) f g
  have hn : c₁*p^(0.431:ℝ) ≤ |H.det| := (e.second _ (sub z)).trans_eq (jac_det ..).symm
  refine area (mul_pos h.cp (by positivity)) hn (show 0 ≤ 4*M*p by positivity) (r,s) ?_
  rintro ⟨a,t⟩ w
  obtain ⟨u,v⟩ := mesh _ z _ w
  have l := e.linear h (sub z) (sub w) u v
  unfold H
  rw [jac_apply,Prod.norm_def]
  exact max_le ((test e.fn _).trans l) ((test e.gn _).trans l)

end
end CoulombR12.MinorDetails
