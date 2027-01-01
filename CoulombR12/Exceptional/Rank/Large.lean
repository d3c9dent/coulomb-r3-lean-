import CoulombR12.Exceptional.Rank.Absorb
import CoulombR12.Exceptional.Rank.Grid

/-! Quantitative rank-two projection for any smooth comparison map with
a merely Lipschitz perturbation of the target. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

def Big (p : ℝ) (j y : R3) : Prop :=
  p^(0.001:ℝ) ≤ ‖j‖ ∧ ∃ f : R3 →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ p^(0.431:ℝ) ≤ ‖minor f j y‖

lemma flat_or_big (p : ℝ) (B : R3 →L[ℝ] R3) (y j : R3) (hj : p^(0.001:ℝ) ≤ ‖j‖) :
    Flat B y j (p^(0.431:ℝ)) ∨ Big p j y ∨ ∃ i, Big p j (B (axis i)) := by
  by_cases h : Flat B y j (p^(0.431:ℝ))
  · exact Or.inl h
  right
  unfold Flat at h
  push Not at h
  obtain ⟨f,hf,e⟩ := h
  by_cases b : ∀ i, ‖minor f j (B (axis i))‖ ≤ p^(0.431:ℝ)
  · exact Or.inl ⟨hj,f,hf,(e b).le⟩
  push Not at b
  obtain ⟨i,z⟩ := b
  exact Or.inr ⟨i,hj,f,hf,z.le⟩

lemma big_closed {X : Type*} [TopologicalSpace X] {j y : X → R3}
    (hj : Continuous j) (hy : Continuous y) (p : ℝ) :
    IsClosed {x | Big p (j x) (y x)} := by
  have cv : Continuous fun a : X × (R3 →L[ℝ] ℝ) => minor a.2 (j a.1) (y a.1) := by
    simp only [minor_apply]
    fun_prop
  have h := project (isCompact_closedBall (0:R3 →L[ℝ] ℝ) 1)
    (isClosed_le (continuous_const (y:=p^(0.431:ℝ))) cv.norm)
  simpa only [Big,ofPred_and,mem_closedBall_zero_iff,mem_ofPred_eq] using
    (isClosed_le (continuous_const (y:=p^(0.001:ℝ))) hj.norm).inter h

theorem Big.narrow (h : Big p j y) (a : Accurate p M) (bj : ‖j‖ ≤ M) (by' : ‖y‖ ≤ M)
    {r t : ℝ} (ut : |t| ≤ p^(0.01:ℝ)) (ur : |r| ≤ p^(0.44:ℝ))
    (e : ‖t • j + r • y‖ ≤ remainder M p |t| |r|) :
    |r| ≤ p^(0.555:ℝ) := by
  obtain ⟨lo,f,hf,m⟩ := h
  refine a _ _ (abs_nonneg _) (abs_nonneg _) ut ur ?_ ?_
  · have b := sub_le_iff_le_add.mp (norm_sub_le_norm_add (t • j) (r • y))
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at b
    rw [mul_comm _ |t|,mul_comm M]
    exact (mul_le_mul_of_nonneg_left lo (abs_nonneg _)).trans
      (b.trans (add_le_add e (mul_le_mul_of_nonneg_left by' (abs_nonneg _))))
  have k := minor_bound hf j (t • j + r • y)
  rw [map_add,map_smul,map_smul,minor_self,smul_zero,zero_add,norm_smul,Real.norm_eq_abs] at k
  rw [mul_comm _ |r|]
  exact (mul_le_mul_of_nonneg_left m (abs_nonneg _)).trans (k.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left bj (by norm_num)) e (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans bj))))

theorem large_projection (rn : 0 ≤ R) (tn : 0 ≤ T) (pp : 0 < p) (pu : p ≤ 1)
    (ac : Accurate p M) {H : ℝ → ℝ → Prop} {U : Set ℝ}
    (hit : ∀ r ∈ U, |r| ≤ R ∧ ∃ t, |t| ≤ T ∧ H r t)
    (e : ∀ r s, H r s → ∃ j y, Big p j y ∧ ‖j‖ ≤ M ∧ ‖y‖ ≤ M ∧
      ∀ a t, H a t → ‖(t-s) • j + (a-r) • y‖ ≤ remainder M p |t-s| |a-r|) :
    volume U ≠ ⊤ ∧ volume.real U ≤ lineCost R T * p^(0.105:ℝ) := by
  apply grid_volume rn tn pp pu hit
  intro s t r a h g x y
  obtain ⟨_,_,b,j,c,z⟩ := e r s h
  exact b.narrow ac j c x y (z a t g)

end Rank
end Exceptional
end
end CoulombR12
