import CoulombR12.NetDetails.Tail

/-! A measurable failure set including samples outside the nonzero-density region. No independence across windows or table rows is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

open ConcentrationDetails
variable {R₀ : Fin m → ℝ}

def rejects (T : Tables B K n R₀ C D) (S : CharacteristicSample B n Ω)
    (j : Fin n) (p : Entry T) : Set Ω :=
  let z := (T p.1).row p.2.1
  let a := timeGridPoint n p.2.2.1.val
  let b := timeGridPoint n p.2.2.2.val
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ endPoint p.1 ∧ b-a ≤ 2*probeH n then
    failure S j z.x z.v (R₀ p.1.1) (Icc a b)
  else ∅

def outside (S : CharacteristicSample B n Ω) :=
  {ω | ∃ j, B.f 0 (S.Z j ω) = 0}

theorem support (S : CharacteristicSample B n Ω) :
    MeasurableSet (outside S) ∧ S.P (outside S) = 0 := by
  constructor
  · simp only [outside,ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_eq_fun
      ((B.hf_meas 0).comp (S.hZ_meas j)) measurable_const
  have ae (j) : ∀ᵐ ω ∂S.P, B.f 0 (S.Z j ω) ≠ 0 := by
    refine ae_of_ae_map (μ:=S.P) (p:=fun z => B.f 0 z ≠ 0) (S.hZ_meas j).aemeasurable ?_
    rw [S.hZ_law,phaseDensity,ae_withDensity_iff (B.hf_meas 0).ennreal_ofReal]
    exact Eventually.of_forall fun z h e => h (by simp [e])
  have joint := ae_all_iff.mpr ae
  have e : ∀ᵐ ω ∂S.P, ω ∉ outside S := joint.mono fun _ h ⟨j,z⟩ => h j z
  simpa using ae_iff.mp e

def failures (T : Tables B K n R₀ C D) (S : CharacteristicSample B n Ω) (j : Fin n) :=
  outside S ∪ ⋃ p, rejects T S j p

theorem combine (T : Tables B K n R₀ C D) (S : CharacteristicSample B n Ω)
    (j : Fin n) {x : ℝ} (xp : 0 ≤ x) (mn : m ≤ n)
    (e : ∀ p, MeasurableSet (rejects T S j p) ∧ S.P.real (rejects T S j p) ≤ x) :
    MeasurableSet (failures T S j) ∧
    S.P.real (failures T S j) ≤ 8*(n:ℝ)^61*Real.exp (D*(probeLog n)^2)*x := by
  have := S.hP
  obtain ⟨a,b⟩ := support S
  refine ⟨a.union (MeasurableSet.iUnion fun p => (e p).1),?_⟩
  have z : S.P.real (outside S) = 0 := by rw [measureReal_def,b,ENNReal.toReal_zero]
  unfold failures
  refine (measureReal_union_le _ _).trans ?_
  rw [z,zero_add]
  refine ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun p _ => (e p).2))).trans ?_
  simpa using mul_le_mul_of_nonneg_right (entries T (Nat.zero_lt_of_lt j.isLt) mn) xp

end
end CoulombR12.NetDetails
