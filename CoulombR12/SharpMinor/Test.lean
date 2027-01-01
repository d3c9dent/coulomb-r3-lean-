import CoulombR12.SharpMinor.Accuracy

/-! A determinant lower bound and C¹,¹ model with Lipschitz target perturbation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SharpMinor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist line_volume lineCost card_grid)
variable {T R M p : ℝ} {j y : R3}

variable {c₁ c₂ : ℝ} {F G j₀ y₀ : ℝ × ℝ → R3}
    {f g : R3 →L[ℝ] ℝ} {E : Set (ℝ × ℝ)}

/-- Two bounded coordinate functionals. The second one evaluates the
two-column exterior product, i.e. the signed two-by-two determinant. -/
theorem pivot (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (a : p^(0.0011:ℝ) ≤ |f j|) (b : p^(0.4311:ℝ) ≤ |f j*g y - f y*g j|) :
    goodPair p j y := by
  refine ⟨a.trans ?_,f,hf,b.trans ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (f.le_of_opNorm_le hf j).trans_eq (one_mul _)
  have h := (g.le_of_opNorm_le hg (minor f j y)).trans_eq (one_mul _)
  rwa [minor_apply,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs] at h

/-- The assumptions are stated directly as the Taylor estimate on F and
the small Lipschitz seminorm of G-F, including on nonconvex hit sets. -/
structure Model (M p : ℝ) (F G j₀ y₀ : ℝ × ℝ → R3) (E : Set (ℝ × ℝ)) : Prop where
  size : ∀ r s, (r,s) ∈ E → ‖j₀ (r,s)‖ ≤ M ∧ ‖y₀ (r,s)‖ ≤ M
  hit : ∀ r s, (r,s) ∈ E → ‖G (r,s)‖ ≤ M*p
  taylor : ∀ r s, (r,s) ∈ E → ∀ a t, (a,t) ∈ E →
    ‖F (a,t) - F (r,s) - ((t-s) • j₀ (r,s) + (a-r) • y₀ (r,s))‖ ≤
      M*(|t-s|+|a-r|)^2
  error : ∀ r s, (r,s) ∈ E → ∀ a t, (a,t) ∈ E →
    ‖(G (a,t) - F (a,t)) - (G (r,s) - F (r,s))‖ ≤
      M*p^(0.45:ℝ)*(|t-s|+|a-r|)

theorem Model.bound (h : Model M p F G j₀ y₀ E) (pp : 0 < p) (mn : 0 ≤ M)
    (r s : ℝ) (x : (r,s) ∈ E) (a t : ℝ) (y : (a,t) ∈ E) :
    ‖(t-s) • j₀ (r,s) + (a-r) • y₀ (r,s)‖ ≤ remainder (2*M) p |t-s| |a-r| := by
  let u := F (a,t) - F (r,s)
  let v := G (a,t) - G (r,s)
  let w := (t-s) • j₀ (r,s) + (a-r) • y₀ (r,s)
  let z := |t-s|+|a-r|
  have zn : 0 ≤ z := by unfold z; positivity
  have b : ‖v‖ ≤ M*p + M*p :=
    (norm_sub_le ..).trans (add_le_add (h.hit _ _ y) (h.hit _ _ x))
  have d : ‖v-u‖ ≤ M*p^(0.45:ℝ)*z := by
    rw [show v-u = (G (a,t) - F (a,t)) - (G (r,s) - F (r,s)) from by unfold u v; abel]
    exact h.error _ _ x _ _ y
  have e : ‖u-w‖ ≤ M*z^2 := h.taylor _ _ x _ _ y
  calc
    ‖w‖ = ‖v - (v-u) - (u-w)‖ := by rw [sub_sub_cancel,sub_sub_cancel]
    _ ≤ ‖v‖ + ‖v-u‖ + ‖u-w‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ 2*M*(p+(z+p^(0.45:ℝ))*z) := by
      linarith only [b,d,e,mul_nonneg mn (sq_nonneg z),
        mul_nonneg (mul_nonneg mn (Real.rpow_pos_of_pos pp (0.45:ℝ)).le) zn]

end
end CoulombR12.SharpMinor
