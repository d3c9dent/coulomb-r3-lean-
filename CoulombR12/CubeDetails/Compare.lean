import CoulombR12.CubeDetails.Square

/-! Compare the close-pair event with the sum over all adjacent cells and bound the latter by the two integrated square sums. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (R : ℝ) (M : Measure X) [IsFiniteMeasure M]

theorem cover (hp : 0 < p) : common F G p ⊆ ⋃ j, sameShift F G p (offset j) := by
  rintro ⟨q,x,y⟩ ⟨h,hf,hg⟩
  obtain ⟨j,e⟩ := neighbors hp h
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr
    ⟨cube p (F.target (q,x)),⟨hf,rfl⟩,hg,e⟩⟩

theorem diagonal (hp : 0 < p) :
    sameShift F F p 0 ⊆ common F F (Real.sqrt 3*p) := by
  intro a h
  obtain ⟨j,⟨hf,hj⟩,hg,hl⟩ := mem_iUnion.mp h
  change cube p (F.target (a.1,a.2.1)) = j at hj
  change cube p (F.target (a.1,a.2.2)) = j+0 at hl
  rw [add_zero] at hl
  exact ⟨diameter hp (hj.trans hl.symm),hf,hg⟩

def adjacent (p : ℝ) (q : X) :=
  ∑ i : Choice, ∑' j, weight F p R j q * weight G p R (j+offset i) q

theorem comparison (hp : 0 < p) :
    (M.prod (pairs R)).real (common F G p) ≤ ∫ q, adjacent F G R p q ∂M := by
  refine (measureReal_mono (cover F G hp)).trans
    ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  unfold adjacent
  rw [integral_finsetSum _ (fun i _ => (cross_fubini (μ:=M) F G p R (offset i)).1)]
  exact Finset.sum_congr rfl fun i _ => (cross_fubini (μ:=M) F G p R (offset i)).2

theorem cross :
    (∫ q, adjacent F G R p q ∂M) ≤
      27 * Real.sqrt (∫ q, ∑' j, weight F p R j q ^ 2 ∂M) *
        Real.sqrt (∫ q, ∑' j, weight G p R j q ^ 2 ∂M) := by
  unfold adjacent
  rw [integral_finsetSum _ (fun i _ => (cross_fubini (μ:=M) F G p R (offset i)).1),
    ←square_fubini,←square_fubini]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (cross_fubini (μ:=M) F G p R (offset i)).2.symm.le.trans
      (shift_cs F G p R (offset i) M))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,choices,nsmul_eq_mul,mul_assoc]
  norm_num

end
end CoulombR12.CubeDetails
