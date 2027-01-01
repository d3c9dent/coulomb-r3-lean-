import CoulombR12.MixedPins.Section

/-! Fibrewise Tonelli bounds and the precise Hölder exponents for the unweighted event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restriction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open MixedPins (equal)
variable {I : Type} [DecidableEq I] {X : Type} [MeasurableSpace X]
    {ν : I → Measure X} [∀ i, SigmaFinite (ν i)]
    {s t : Finset I} {p : I → X} {f g : (I → X) → ℝ≥0∞} {b c : ℝ≥0∞}

lemma margin (a : s ⊆ t) (mf : Measurable f) (mg : Measurable g)
    (h : ∀ q, equal t p q → lmarginal ν s f q ≤ b * g q) :
    lmarginal ν t f p ≤ b * lmarginal ν (t \ s) g p := by
  have e := lmarginal_union ν f mf (Finset.sdiff_disjoint (t:=t) (s:=s))
  rw [Finset.sdiff_union_of_subset a] at e
  rw [e]
  unfold lmarginal
  refine le_trans (lintegral_mono (g:=fun y => b * g (updateFinset p (t \ s) y)) ?_) ?_
  · intro y
    apply h
    intro j hj
    have d : j ∉ t \ s := fun l => hj (Finset.mem_sdiff.mp l).1
    simp only [updateFinset_def,d,↓reduceDIte]
  exact (lintegral_const_mul _ (mg.comp measurable_updateFinset)).le

lemma const_margin (a : s ⊆ t) (mf : Measurable f)
    (h : ∀ q, equal t p q → lmarginal ν s f q ≤ b) :
    lmarginal ν t f p ≤ b * ∏ j ∈ t \ s, ν j univ := by
  have e := lmarginal_union ν f mf (Finset.sdiff_disjoint (t:=t) (s:=s))
  rw [Finset.sdiff_union_of_subset a] at e
  rw [e]
  unfold lmarginal
  refine le_trans (lintegral_mono (g:=fun _ => b) ?_) ?_
  · intro y
    apply h
    intro j hj
    have d : j ∉ t \ s := fun l => hj (Finset.mem_sdiff.mp l).1
    simp only [updateFinset_def,d,↓reduceDIte]
  rw [lintegral_const,Measure.pi_univ,← Finset.prod_attach (t \ s)]
  exact le_rfl

def mass (ν : I → Measure X) (t : Finset I) := ∏ j ∈ t, ν j univ

def onSet (f : (I → X) → ℝ≥0∞) := {q | f q ≠ 0}.indicator (fun _ => (1:ℝ≥0∞))

omit [∀ i, SigmaFinite (ν i)] in
lemma holder (mf : Measurable f)
    (h : lmarginal ν t (fun q => f q ^ (5/4:ℝ)) p ≤ b ^ (5/4:ℝ) * c) :
    lmarginal ν t f p ≤
      b * (c ^ (4/5:ℝ) * lmarginal ν t (onSet f) p ^ (1/5:ℝ)) := by
  have mg : Measurable (onSet f) := measurable_const.indicator (measurableSet_eq_fun mf (measurable_const (a:=(0:ℝ≥0∞))) |>.compl)
  have hpq : Real.HolderConjugate (5/4 : ℝ) 5 := by constructor <;> norm_num
  let μ := Measure.pi fun j : t => ν j
  have a : ∀ q, f q * onSet f q = f q := by intro q; by_cases v : f q = 0 <;> simp [onSet,v]
  have d : ∀ q, (onSet f q) ^ (5:ℝ) = onSet f q := by
    intro q
    by_cases v : f q = 0 <;> simp [onSet,v]
  have l := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f:=fun y => f (updateFinset p t y)) (g:=fun y => onSet f (updateFinset p t y))
    (mf.comp measurable_updateFinset).aemeasurable (mg.comp measurable_updateFinset).aemeasurable
  simp only [Pi.mul_apply,a,d,show 1 / (5 / 4:ℝ) = 4/5 by norm_num] at l
  refine l.trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 4/5)).trans ?_) _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul]
  norm_num

end
end CoulombR12.Restriction
