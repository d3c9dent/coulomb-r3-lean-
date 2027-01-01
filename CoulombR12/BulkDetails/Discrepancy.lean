import CoulombR3.Section1.BulkProof

/-! Monotonicity of the exact internal impulses and the spatial field discrepancy, with the final time fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BulkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}

variable {U : Finset (Fin n)}

def distance (P : GroupSystem n) (S : CharacteristicSample B n Ω) (ω : Ω) (i : Fin n) (t : ℝ) :=
  ‖P.x i t - S.Y i t ω‖

def impulse (P : GroupSystem n) (i : Fin n) (U : Finset (Fin n)) (t : ℝ) :=
  ∑ j ∈ U, P.I_int i j (Icc 0 t)

theorem increasing (p : IsPhysicalSystem B S ω s P) (hi : i ∉ U) (t₀ : 0 ≤ t) (ts : t ≤ s)
    (a : ℝ) (ht : a ≤ t) : impulse P i U a ≤ impulse P i U t := by
  refine Finset.sum_le_sum fun j h => P.I_int_mono_of_subset i j (Icc_subset_Icc_right ht)
    (integrableOn_inv_bulkR_Icc p ?_ t₀ ts)
  exact fun l => hi (l.symm ▸ h)

theorem distance_c (p : IsPhysicalSystem B S ω s P) (i : Fin n) :
    ContinuousOn (distance P S ω i) (Icc 0 s) := by
  obtain ⟨_,e,a,b,_,_⟩ := isPhysical_facts p
  have x := P.hx_cont i
  rw [a,b] at x
  exact (x.sub ((S.continuousOn_Y i ω).mono (Icc_subset_Icc_right e))).norm

theorem field (p : IsPhysicalSystem B S ω s P) (i : Fin n) (ht : t ∈ Icc 0 s)
    (a : ℝ) (ha : a ∈ Icc 0 t) :
    ‖∫ u in (0:ℝ)..a, B.E u (P.x i u) - B.E u (S.Y i u ω)‖ ≤
      B.L0 * ∫ u in (0:ℝ)..t, distance P S ω i u := by
  have z := (isPhysical_facts p).2.1
  have c := (continuousOn_bulkE p i).sub (continuousOn_characteristicE (S:=S) (ω:=ω) z i)
  have h : IntervalIntegrable (distance P S ω i) volume 0 t := ((distance_c p i).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have l : (∫ u in (0:ℝ)..a, distance P S ω i u) ≤
      ∫ u in (0:ℝ)..t, distance P S ω i u := by
    rw [intervalIntegral.integral_of_le ha.1,intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set h.1 (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right ha.2))
  refine (intervalIntegral.norm_integral_le_integral_norm ha.1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l B.hL0)
  rw [←intervalIntegral.integral_const_mul]
  have sub : Icc 0 a ⊆ Icc 0 s := Icc_subset_Icc_right (ha.2.trans ht.2)
  refine intervalIntegral.integral_mono_on ha.1
    ((c.norm.mono sub).intervalIntegrable_of_Icc ha.1)
    (((distance_c p i).mono sub).intervalIntegrable_of_Icc ha.1 |>.const_mul _) ?_
  exact fun t h => B.hE_lip t (Icc_subset_Icc_right z (sub h)) _ _

end
end CoulombR12.BulkDetails
