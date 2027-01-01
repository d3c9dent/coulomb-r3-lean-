import CoulombR12.Units.Domain

/-! The integration domain in (W) and its volume-preserving permutation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

abbrev Dates := ℝ × ℝ
abbrev Triple := R3 × R3 × R3

/-- Both time orders, with the two endpoints included. -/
def Ω (T d : ℝ) : Set Dates :=
  {st | st.1 ∈ Icc 0 T ∧ st.2 ∈ Icc 0 T ∧ d ≤ |st.2-st.1|}

def balls (R : ℝ) : Set Triple := ball 0 R ×ˢ ball 0 R ×ˢ ball 0 R

/-- From the order of integration in (W) to the order used for slicing
by launch spacetime point, observation time and pair of velocities. -/
def arrange : Dates × Triple ≃ᵐ Test where
  toFun a := (((a.1.1,a.2.1),a.1.2),a.2.2)
  invFun b := ((b.1.1.1,b.1.2),b.1.1.2,b.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun a : Dates × Triple => (((a.1.1,a.2.1),a.1.2),a.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun b : Test => ((b.1.1.1,b.1.2),b.1.1.2,b.2))
    fun_prop

theorem arrange_volume : MeasurePreserving arrange volume volume := by
  have h₁ : MeasurePreserving (fun a : Dates × R3 => ((a.1.1,a.2),a.1.2))
      volume volume := by
    have h : MeasurePreserving (fun a : ℝ × ℝ × R3 => (a.1,a.2.2,a.2.1))
        volume volume :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure R3)))
    exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc).comp
      (h.comp volume_preserving_prodAssoc)
  exact (h₁.prod (MeasurePreserving.id (volume : Measure Pair))).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)

theorem arrange_tests (T R d : ℝ) :
    MeasurePreserving arrange ((volume.restrict (Ω T d)).prod (volume.restrict (balls R)))
      (tests T R d) := by
  have e : arrange ⁻¹' Units.domain T R d = Ω T d ×ˢ balls R := by
    ext ⟨⟨s,t⟩,x,v,w⟩
    change ((d ≤ |t-s| ∧ (s ∈ Icc 0 T ∧ x ∈ ball 0 R) ∧ t ∈ Icc 0 T) ∧
      (v ∈ ball 0 R ∧ w ∈ ball 0 R)) ↔
      (s ∈ Icc 0 T ∧ t ∈ Icc 0 T ∧ d ≤ |t-s|) ∧
      (x ∈ ball 0 R ∧ v ∈ ball 0 R ∧ w ∈ ball 0 R)
    tauto
  rw [Units.tests_domain,Measure.prod_restrict,← e]
  exact arrange_volume.restrict_preimage (Units.domain_meas T R d)

end
end CoulombR12.Statement
