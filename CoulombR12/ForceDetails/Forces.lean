import CoulombR12.BulkDetails.Shift

/-! The two particlewise forces and the L¹ comparison cost on a window. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}

def actual (P : GroupSystem n) (i : Fin n) (U : Finset (Fin n)) (j : Fin n) (t : ℝ) : R3 :=
  if j ∉ U ∧ j ≠ i then bulkPairForce P i j t else 0

def star (P : GroupSystem n) (S : CharacteristicSample B n Ω) (ω : Ω)
    (i : Fin n) (R : ℝ) (j : Fin n) (t : ℝ) : R3 :=
  if probeD R (P.v i) (fun u => S.U j u ω) t ≤ ‖P.x i t - S.Y j t ω‖
    then (n:ℝ)⁻¹ • coulombK (P.x i t - S.Y j t ω) else 0

def error (P : GroupSystem n) (S : CharacteristicSample B n Ω) (ω : Ω)
    (i : Fin n) (U : Finset (Fin n)) (R : ℝ) (J : Set ℝ) (j : Fin n) : ℝ :=
  ∫ t in J, ‖actual P i U j t - star P S ω i R j t‖

theorem actual_int (p : IsPhysicalSystem B S ω s P) (l : J ⊆ Icc 0 s) :
    IntegrableOn (actual P i U j) J volume := by
  by_cases h : j ∉ U ∧ j ≠ i
  · have e : actual P i U j = fun t => bulkPairForce P i j t := funext fun t => ite_eq_left h
    rw [e]
    exact ((continuousOn_bulkPairForce p h.2.symm).integrableOn_compact isCompact_Icc).mono_set l
  · have e : actual P i U j = fun _ => 0 := funext fun t => ite_eq_right h
    rw [e]
    exact integrableOn_zero

theorem actual_value (P : GroupSystem n) (i : Fin n) (U : Finset (Fin n))
    (J : Set ℝ) (j : Fin n) :
    (∫ t in J, ‖actual P i U j t‖) = if j ∉ U ∧ j ≠ i then P.I_int i j J else 0 := by
  by_cases h : j ∉ U ∧ j ≠ i
  · simp only [actual,ite_eq_left h,norm_bulkPairForce,integral_const_mul,GroupSystem.I_int]
  · simp [actual,ite_eq_right h]

theorem actual_sum (P : GroupSystem n) (i : Fin n) (U H : Finset (Fin n)) (J : Set ℝ) :
    (∑ j ∈ H, ∫ t in J, ‖actual P i U j t‖) =
      ∑ j ∈ H.filter (fun j => j ∉ U ∧ j ≠ i), P.I_int i j J := by
  simp only [actual_value,Finset.sum_filter]

theorem paths (p : IsPhysicalSystem B S ω s P) (bs : b ≤ s) (i j : Fin n) :
    ContinuousOn (P.x i) (Icc 0 b) ∧ ContinuousOn (P.v i) (Icc 0 b) ∧
    ContinuousOn (fun t => S.Y j t ω) (Icc 0 b) ∧
    ContinuousOn (fun t => S.U j t ω) (Icc 0 b) := by
  obtain ⟨_,h,x,y,_⟩ := isPhysical_facts p
  have l : Icc 0 b ⊆ Icc 0 s := Icc_subset_Icc_right bs
  have m : Icc 0 b ⊆ Icc 0 B.T := Icc_subset_Icc_right (bs.trans h)
  refine ⟨ContinuousOn.mono ?_ l,ContinuousOn.mono ?_ l,
    (S.continuousOn_Y j ω).mono m,(S.continuousOn_U j ω).mono m⟩
  · simpa [GroupSystem.J,x,y] using P.hx_cont i
  · simpa [GroupSystem.J,x,y] using P.hv_cont i

end
end CoulombR12.ForceDetails
