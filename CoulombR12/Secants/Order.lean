import CoulombR12.Secants.Sum
import CoulombR12.Returns.Chart
import CoulombR12.Returns.Cross
import CoulombR12.Units.Domain

/-! Order the two-velocity test so that one velocity and observation time form the fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Set Test}
open Returns.Overlap (Family common common_meas)
open CoulombR12.Units (tests_domain domain_meas)

abbrev Base := Launch × R3

def arrange (y : Base × Vars) : Test := ((y.1.1,y.2.2),y.1.2,y.2.1)

theorem arrange_preserves : MeasurePreserving arrange volume volume :=
  (Chart.shuffle Launch R3 ℝ R3).comp
    ((MeasurePreserving.id (volume : Measure Base)).prod Measure.measurePreserving_swap)

def bases (T R : ℝ) : Set Base := (Icc 0 T ×ˢ ball (0:R3) R) ×ˢ ball (0:R3) R

def tails (T R : ℝ) : Set Vars := ball (0:R3) R ×ˢ Icc 0 T

lemma bases_meas (T R : ℝ) : MeasurableSet (bases T R) :=
  (measurableSet_Icc.prod measurableSet_ball).prod measurableSet_ball

lemma tails_meas (T R : ℝ) : MeasurableSet (tails T R) :=
  measurableSet_ball.prod measurableSet_Icc

theorem ordered (d : ℝ) (hm : MeasurableSet A) {T R : ℝ}
    (h : ∀ y ∈ bases T R, volume.real {u : Vars |
      arrange (y,u) ∈ A ∩ Units.domain T R d} ≤ C) :
    (tests T R d).real A ≤ volume.real (bases T R) * C := by
  let B := bases T R
  let U := tails T R
  let L := arrange ⁻¹' (A ∩ Units.domain T R d)
  have z : L ⊆ B ×ˢ U := by
    rintro ⟨⟨l,v⟩,w,t⟩ ⟨_,⟨_,e,f⟩,i,j⟩
    exact ⟨⟨e,i⟩,j,f⟩
  have m : MeasurableSet L := arrange_preserves.measurable (hm.inter (domain_meas ..))
  have i : IsFiniteMeasure (volume.restrict B) := by
    change IsFiniteMeasure (volume.restrict (((Icc 0 T) ×ˢ ball (0:R3) R) ×ˢ ball (0:R3) R))
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact inferInstanceAs (IsFiniteMeasure ((launches T R).prod (velocities R)))
  have j : IsFiniteMeasure (volume.restrict U) := by
    rw [show U = ball (0:R3) R ×ˢ Icc (0:ℝ) T from rfl,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact inferInstanceAs (IsFiniteMeasure ((velocities R).prod (times T)))
  have t : ((volume.restrict B).prod (volume.restrict U)).real L ≤
      (volume.restrict B).real univ * C := by
    refine fibre_bound m ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (bases_meas T R)] with y hy
    have d' : Prod.mk y ⁻¹' L ⊆ U := fun u hu => (z hu).2
    rw [fibre,measureReal_def,Measure.restrict_apply
      (m.preimage (show Measurable (Prod.mk y : Vars → Base × Vars) by fun_prop)),inter_eq_self_of_subset_left d']
    exact h y hy
  rw [Measure.prod_restrict,← Measure.volume_eq_prod,measureReal_def,
    Measure.restrict_apply m,inter_eq_self_of_subset_left z,measureReal_def,
    Measure.restrict_apply_univ] at t
  rw [tests_domain,measureReal_def,Measure.restrict_apply hm,
    ← arrange_preserves.measure_preimage (hm.inter (domain_meas ..)).nullMeasurableSet]
  exact t

end
end CoulombR12.Secants
