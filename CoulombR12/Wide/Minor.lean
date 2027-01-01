import CoulombR12.Wide.Pivot

/-! Selecting a pair of columns from the actual singular value hypothesis. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

lemma five_minors {u : R3} (hg : ‖g‖ ≤ L)
    (rn : 0 ≤ r) (sm : ∀ i, ‖minor f u (vector B y j i)‖ ≤ r) (h : Five) :
    ‖minor f u (combine B (y - B g) j h)‖ ≤ (5+3*L)*r*‖h‖ := by
  have b (w : R3) : ‖minor f u (B w)‖ ≤ 3*r*‖w‖ :=
    extend_axis ((minor f u).comp B) (fun i => sm (some (some i))) w
  have a : ‖minor f u (y-B g)‖ ≤ r+3*r*L := by
    rw [map_sub]
    exact (norm_sub_le ..).trans (add_le_add (sm (some none))
      ((b g).trans (mul_le_mul_of_nonneg_left hg (by positivity))))
  obtain ⟨lo,hi,d⟩ := five_bound h
  rw [combine_apply,map_add,map_add,map_smul,map_smul]
  have l := (norm_nonneg g).trans hg
  apply le_trans (b:=3*r*‖h‖+‖h‖*(r+3*r*L)+‖h‖*r)
  swap
  · exact le_of_eq (by ring)
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((b _).trans (mul_le_mul_of_nonneg_left lo (by positivity))) ?_)) ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hi a (norm_nonneg _) (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul d (show ‖minor f u j‖ ≤ r from sm none) (norm_nonneg _) (norm_nonneg _)

/-- A suitable two-column minor and a lower bound on its pivot.
The two chosen directions can be any of the five coordinates. -/
def goodPair (p : ℝ) (x y : R3) : Prop :=
  p^(0.002:ℝ) ≤ ‖x‖ ∧ ∃ f : R3 →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ p^(0.433:ℝ) ≤ ‖minor f x y‖

theorem pair_of_rank (L : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (B : R3 →L[ℝ] R3) (y j g x : R3), ‖g‖ ≤ L →
    p^(0.43:ℝ) ≤ sigma (combine B (y - B g) j) 1 → p^(0.002:ℝ) ≤ ‖x‖ →
    ∃ i : Axis, goodPair p x (vector B y j i) := by
  filter_upwards [scale_small (by norm_num : (0.432:ℝ) < 0.433) (5+3*L) zero_lt_one,
    self_mem_nhdsWithin] with p a t B y j g x b lo hi
  have pp : 0 < p := t
  obtain ⟨f,hf,q⟩ := exists_dual_vector'' ℝ x
  let Z := combine B (y-B g) j
  obtain ⟨h,ne,orth,incr⟩ := crosses Z (f.comp Z)
  by_contra none
  have sm (i : Axis) : ‖minor f x (vector B y j i)‖ ≤ p^(0.433:ℝ) :=
    le_of_not_gt fun h => none ⟨i,hi,f,hf,h.le⟩
  have e := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right lo (norm_nonneg _)).trans incr)
    (by positivity : 0 ≤ p^(0.002:ℝ))).trans
    ((minor_small q hi (show f (Z h) = 0 from orth)).trans
      (five_minors b (by positivity) sm h))
  rw [←mul_assoc,←Real.rpow_add pp,show (0.002:ℝ)+0.43 = 0.432 by norm_num] at e
  rw [one_mul] at a
  exact a.not_ge (le_of_mul_le_mul_right e (norm_pos_iff.mpr ne))

def posColumn (P : Density T) (e : Site) (v : R3) (y : PhasePoint) (t : ℝ) :=
  vector (blockB P e.1.1 t (e.1.2,v)) (blockA P e.1.1 t (e.1.2,v) (e.2-v))
    (jump P e.1 v y t)

theorem selected (P : Density T) (R : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (e : Site) (v : R3) (y : PhasePoint) (t : ℝ),
    e.1.1 ∈ Icc 0 T → t ∈ Icc 0 T → ‖e.2‖ ≤ R → ‖v‖ ≤ R →
    p^(0.001:ℝ) ≤ ‖v-e.2‖ → p^(0.43:ℝ) ≤ sigma (matrix P e v y t) 1 →
    ∃ i k : Axis, goodPair p (posColumn P e v y t i) (posColumn P e v y t k) := by
  filter_upwards [pivot P (2*R),pair_of_rank P.M] with p h m e v y t ha ht hu hv lo hi
  rw [norm_sub_rev] at lo
  have w := (norm_sub_le e.2 v).trans ((add_le_add hu hv).trans_eq (two_mul R).symm)
  obtain ⟨i,g⟩ := h _ ha _ ht (e.1.2,v) _ w lo (jump P e.1 v y t)
  have u : ‖field P e.1‖ ≤ P.M := by rw [at_launch P ha]; exact P.be _ ha _
  exact ⟨i,m _ _ _ _ _ u hi g⟩

end
end CoulombR12.Wide
