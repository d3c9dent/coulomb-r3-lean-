import CoulombR12.SharpMinor.Rectangle
import CoulombR12.SharpMinor.Test

/-! Uniform planar hit bound in the high-rank estimate. -/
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

/-- Equation (exception:minor) with its printed exponent. The constants
and the small-p threshold are uniform in both coordinates and both maps.
Order the two inputs as (transverse,pivot). No derivative of G is used. -/
theorem minor_volume (rn : 0 ≤ R) (tn : 0 ≤ T) (mn : 0 ≤ M)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ E : Set (ℝ × ℝ), IsCompact E →
    (∀ r t, (r,t) ∈ E → |r| ≤ R ∧ |t| ≤ T) →
    ∀ F G j₀ y₀ : ℝ × ℝ → R3, Model M p F G j₀ y₀ E →
    ∀ f g : R3 →L[ℝ] ℝ, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      (∀ z ∈ E, c₂ * p^(0.001:ℝ) ≤ |f (j₀ z)|) →
      (∀ z ∈ E, c₁ * p^((0.43:ℝ)+0.001) ≤
        |f (j₀ z)*g (y₀ z) - f (y₀ z)*g (j₀ z)|) →
      volume.real E ≤ fee R T * p^((2:ℝ)-2*0.43-10*0.001) := by
  have u := scale_small (by norm_num : (0.001:ℝ) < 0.0011) 1 h₂
  have v := scale_small (by norm_num : (0.43:ℝ)+0.001 < 0.4311) 1 h₁
  have kn : 0 ≤ 2 * M := by positivity
  filter_upwards [u,v,accuracy kn,exact_line kn,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with p a b h e hp pu E m box F G j y W f g fn gn x z
  have pp : 0 < p := hp
  have l : p ≤ 1 := (show p < 1 from pu).le
  rw [one_mul] at a b
  have c : 0 ≤ fee R T := by unfold fee lineCost; positivity
  refine (rectangle rn tn pp l h e m box ?_).trans
    (mul_le_mul_of_nonneg_left (mono pp l (by norm_num)) c)
  intro r s k
  obtain ⟨i,jb⟩ := W.size _ _ k
  exact ⟨j (r,s),y (r,s),pivot fn gn (a.le.trans (x _ k)) (b.le.trans (z _ k)),
    by linarith,by linarith,W.bound pp mn r s k⟩

end
end CoulombR12.SharpMinor
