import CoulombR12.Route.Strip

/-! Restriction to nonnegative dates and an explicit bound on the two discarded strips, under the original signed product. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a T D R s t u r δ η N L K c : ℝ} {e : RoughPin} {m n : Measure R3}
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] {U : Set (RoughPin × RoughPin)}

def phys (T : ℝ) : Set RoughPin := Icc 0 T ×ˢ univ
def live (T : ℝ) : Set (RoughPin × RoughPin) := phys T ×ˢ phys T

lemma live_meas (T : ℝ) : MeasurableSet (live T) :=
  (measurableSet_Icc.prod MeasurableSet.univ).prod (measurableSet_Icc.prod MeasurableSet.univ)

theorem signed_one (a T : ℝ) (h : 0 < R) (m : Measure R3) [IsProbabilityMeasure m] :
    (FreePin.ref a T R m).restrict (phys T) ≤ Fork.ref T R m := by
  have := Fork.velocity_finite h
  rw [FreePin.ref,phys,←Measure.prod_restrict,Measure.restrict_univ]
  exact Measure.prod_mono (Measure.restrict_mono le_rfl Measure.restrict_le_self) le_rfl

theorem signed_both (a T : ℝ) (h : 0 < R) (m n : Measure R3)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] :
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)).restrict (live T) ≤
      (Fork.ref T R m).prod (Fork.ref T R n) := by
  have := ref_finite h a T m
  have := ref_finite h a T n
  have := Fork.velocity_finite h
  have : IsFiniteMeasure (Fork.ref T R m) := by unfold Fork.ref; infer_instance
  have : IsFiniteMeasure (Fork.ref T R n) := by unfold Fork.ref; infer_instance
  rw [live,←Measure.prod_restrict]
  exact Measure.prod_mono (signed_one a T h m) (signed_one a T h n)

def removed (a T R : ℝ) := 2*toll a T R*mass a T R

lemma removed_nn (j : -a ≤ T) (R : ℝ) : 0 ≤ removed a T R :=
  mul_nonneg (mul_nonneg (by norm_num) (toll_nn j R)) (mass_nn j R)

theorem remove (j : -a ≤ T) (h : 0 < R) (dp : 0 < δ) (du : δ ≤ 1)
    (b : ∀ z ∈ U, z.1.1 ≤ T ∧ z.2.1 ≤ T ∧ Permit δ z.1 ∧ Permit δ z.2) :
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤
      ENNReal.ofReal (removed a T R*δ) + ((Fork.ref T R m).prod (Fork.ref T R n)) (U ∩ live T) := by
  have := ref_finite h a T m
  have := ref_finite h a T n
  have k := live_meas T
  have s : U ⊆ ((low δ ×ˢ univ) ∪ (univ ×ˢ low δ)) ∪ (U ∩ live T) := by
    intro e he
    obtain ⟨l,r,i,g⟩ := b e he
    rcases lt_or_ge e.1.1 0 with f|f
    · exact .inl (.inl ⟨early i f dp,trivial⟩)
    rcases lt_or_ge e.2.1 0 with z|z
    · exact .inl (.inr ⟨trivial,early g z dp⟩)
    exact .inr ⟨he,⟨⟨f,l⟩,trivial⟩,⟨⟨z,r⟩,trivial⟩⟩
  refine (measure_mono s).trans ((measure_union_le ..).trans (add_le_add ?_ ?_))
  · refine (measure_union_le ..).trans ?_
    rw [Measure.prod_prod,Measure.prod_prod,mul_comm (FreePin.ref a T R m univ)]
    refine (add_le_add (mul_le_mul' (early_cost j h dp du m) (ref_cost j h n))
      (mul_le_mul' (early_cost j h dp du n) (ref_cost j h m))).trans_eq ?_
    have := toll_nn j R
    rw [←two_mul,←ENNReal.ofReal_mul (by positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold removed
    ring
  have q := Measure.le_iff'.mp (signed_both a T h m n) (U ∩ live T)
  rwa [Measure.restrict_apply' k,inter_assoc,inter_self] at q


end
end CoulombR12.Route
