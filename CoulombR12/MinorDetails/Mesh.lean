import CoulombR12.MinorDetails.Ellipse

/-! One product grid is enough. Its two spacings are p^(c+3κ) and η p^κ. No measurability of the slice is needed. -/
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

lemma mesh_area {U V A : ℝ} (rn : 0 ≤ R) (tn : 0 ≤ T)
    (up : 0 < U) (ul : U ≤ 1) (vp : 0 < V) (vl : V ≤ 1) (an : 0 ≤ A)
    (box : ∀ z ∈ E, |z.1| ≤ R ∧ |z.2| ≤ T)
    (fee : ∀ S ⊆ E, (∀ z ∈ S, ∀ w ∈ S, |w.2-z.2| ≤ V ∧ |w.1-z.1| ≤ U) →
      volume S ≤ ENNReal.ofReal A) :
    volume E ≤ ENNReal.ofReal (((2*R+1)/U * ((2*T+1)/V)) * A) := by
  let cells := (grid R U) ×ˢ (grid T V)
  let key (z : ℝ × ℝ) := (cell R U z.1,cell T V z.2)
  let slice (m : ℕ × ℕ) := {z ∈ E | key z = m}
  have sub : E ⊆ ⋃ m ∈ cells, slice m := by
    intro z hz
    obtain ⟨r,t⟩ := box _ hz
    exact mem_iUnion₂.mpr ⟨key z,Finset.mem_product.mpr ⟨cell_mem r up,cell_mem t vp⟩,hz,rfl⟩
  have b (m : ℕ × ℕ) (_ : m ∈ cells) : volume (slice m) ≤ ENNReal.ofReal A := by
    refine fee _ (fun _ i => i.1) ?_
    intro z i w j
    have e := i.2.trans j.2.symm
    obtain ⟨r,t⟩ := box _ i.1
    obtain ⟨r',t'⟩ := box _ j.1
    exact ⟨cell_dist t t' vp (congrArg Prod.snd e),cell_dist r r' up (congrArg Prod.fst e)⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le cells slice).trans
    ((Finset.sum_le_sum b).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ an
  unfold cells
  rw [Finset.card_product,Nat.cast_mul]
  exact mul_le_mul (card_grid rn up ul) (card_grid tn vp vl) (by positivity) (by positivity)

def charge (R T M c₁ η : ℝ) := (2*R+1) * (2*T+1) * (8*M)^2 / (η*c₁)

lemma fee_identity (pp : 0 < p) (ep : 0 < η) (cp : 0 < c₁) :
    ((2*R+1)/p^(0.433:ℝ) * ((2*T+1)/(η*p^(0.001:ℝ))))*areaFee M c₁ p =
      charge R T M c₁ η * p^(1.135:ℝ) := by
  have e : p^2 = p^(0.433:ℝ) * p^(0.001:ℝ) * p^(0.431:ℝ) * p^(1.135:ℝ) := by
    rw [←Real.rpow_add pp,←Real.rpow_add pp,←Real.rpow_add pp]
    norm_num
  unfold charge areaFee
  field_simp
  linear_combination (2*R+1)*(2*T+1)*(8*M)^2 * e

end
end CoulombR12.MinorDetails
