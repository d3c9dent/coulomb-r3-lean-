import CoulombR12.MinorDetails.Mesh

/-! Equation exception:minor by the pivot, strip and ellipse argument. The result is an outer-measure bound for arbitrary bounded hit sets. -/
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

theorem Slice.estimate (e : Slice M c₁ c₂ p F G j₀ y₀ f g E) (h : Ready M c₁ c₂ η p)
    (rn : 0 ≤ R) (tn : 0 ≤ T) (box : ∀ z ∈ E, |z.1| ≤ R ∧ |z.2| ≤ T) :
    volume E ≤ ENNReal.ofReal (charge R T M c₁ η * p^(1.135:ℝ)) := by
  have pp := h.pp
  have cp := h.cp
  have an : 0 ≤ areaFee M c₁ p := by unfold areaFee;positivity
  have k := mesh_area rn tn h.second.1 h.second.2 h.first.1 h.first.2 an box
    (fun _ sub => e.ellipse h sub)
  rwa [fee_identity pp h.ep h.cp] at k

/-- The grid saves a factor p^κ compared with counting the full
transverse range independently in every small square. The stated
bound records both exponents used in the manuscript. -/
theorem minor (rn : 0 ≤ R) (tn : 0 ≤ T) (mn : 0 ≤ M) (cp : 0 < c₁) (cp' : 0 < c₂) :
    ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ E : Set (ℝ × ℝ),
      (∀ z ∈ E, |z.1| ≤ R ∧ |z.2| ≤ T) →
      ∀ (F G j₀ y₀ : ℝ × ℝ → R3) (f g : R3 →L[ℝ] ℝ),
      Slice M c₁ c₂ p F G j₀ y₀ f g E →
      volume E ≤ ENNReal.ofReal (C * p^((2:ℝ) - 2*0.43 - 6*0.001)) ∧
      volume E ≤ ENNReal.ofReal (C * p^((2:ℝ) - 2*0.43 - 10*0.001)) := by
  obtain ⟨η,ep,s⟩ := setup mn cp cp'
  let D := charge R T M c₁ η
  have dn : 0 ≤ D := by unfold D charge;positivity
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [s] with p h E box F G j₀ y₀ f g e
  have b := e.estimate h rn tn box
  have i (r : ℝ) (u : r ≤ 1.135) : volume E ≤ ENNReal.ofReal ((D+1) * p^r) :=
    b.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (show D ≤ D+1 by linarith)
      (mono h.pp h.pu u) (Real.rpow_nonneg h.pp.le _) (by positivity)))
  exact ⟨i _ (by norm_num),i _ (by norm_num)⟩

end
end CoulombR12.MinorDetails
