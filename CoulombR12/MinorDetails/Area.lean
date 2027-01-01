import CoulombR12.SharpMinor.Bound

/-! Change of variables for a projected two-dimensional ellipse, in the coordinate order (transverse, pivot). -/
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

def jac (j v : R3) (f g : R3 →L[ℝ] ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![f v, f j; g v, g j]

lemma jac_det (j v : R3) (f g : R3 →L[ℝ] ℝ) :
    |(jac j v f g).det| = |f j*g v - f v*g j| := by
  rw [jac,←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    LinearMap.toMatrix_toLin,Matrix.det_fin_two]
  exact abs_sub_comm _ _

lemma jac_apply (j v : R3) (f g : R3 →L[ℝ] ℝ) (u : ℝ × ℝ) :
    jac j v f g u = (f (u.2 • j + u.1 • v),g (u.2 • j + u.1 • v)) := by
  rw [jac,Matrix.toLin_finTwoProd_apply]
  simp only [map_add,map_smul,smul_eq_mul]
  apply Prod.ext <;> dsimp <;> ring

theorem area {H : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (dp : 0 < D) (hn : D ≤ |H.det|)
    (an : 0 ≤ A) (z : ℝ × ℝ) (h : ∀ w ∈ E, ‖H (w-z)‖ ≤ A) :
    volume E ≤ ENNReal.ofReal ((2*A)^2 / D) := by
  have nz := abs_pos.mp (dp.trans_le hn)
  let V := Icc ((H z).1-A) ((H z).1+A) ×ˢ Icc ((H z).2-A) ((H z).2+A)
  have sub : E ⊆ H ⁻¹' V := by
    intro w i
    have hw := h w i
    rw [map_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at hw
    obtain ⟨l₁,l₂⟩ := abs_le.mp (max_le_iff.mp hw).1
    obtain ⟨r₁,r₂⟩ := abs_le.mp (max_le_iff.mp hw).2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  refine (measure_mono sub).trans ?_
  rw [Measure.addHaar_preimage_linearMap _ nz,abs_inv]
  have size : volume V = ENNReal.ofReal ((2*A)^2) := by
    unfold V
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      show ∀ u, u+A-(u-A) = 2*A by intro u;ring]
    rw [show (H z).2+A-((H z).2-A) = 2*A by ring,← ENNReal.ofReal_mul (by positivity),sq]
  rw [size,← ENNReal.ofReal_mul (by positivity),div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le dp hn |>.trans_eq (one_div D) |>
      fun u => (one_div |H.det|).symm.trans_le u) (sq_nonneg _))

end
end CoulombR12.MinorDetails
