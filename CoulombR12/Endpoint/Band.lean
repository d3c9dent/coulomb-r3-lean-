import CoulombR12.Endpoint.Area

/-! Fubini for two-time strips of small excess length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

open Returns
variable {B : ℝ} {o : Observation}

def Shape (P : Density T) (R d l p B : ℝ) :=
  ∀ o : Observation, o.1.1 ∈ Icc 0 T → o.2 ∈ Icc 0 T → d ≤ |o.2-o.1.1| →
    ‖o.1.2‖ ≤ R → l ≤ gap T o → ∀ v : R3, ‖v‖ ≤ R →
      volume.real ({w | dist (pos P o v) (pos P o w) ≤ p} ∩ ball 0 R) ≤ B

theorem ae_space (T R d : ℝ) : ∀ᵐ o ∂away T R d, ‖o.1.2‖ ≤ R := by
  have a : ∀ᵐ x ∂velocities R, ‖x‖ ≤ R :=
    (ae_restrict_mem measurableSet_ball).mono fun _ h => (mem_ball_zero_iff.mp h).le
  have b : ∀ᵐ y ∂launches T R, ‖y.2‖ ≤ R :=
    Measure.quasiMeasurePreserving_snd.ae a
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae b)

def band (P : Density T) (l r p : ℝ) := hit P p ∩ (strip T l r ×ˢ (univ : Set Pair))

lemma band_meas (P : Density T) (l r p : ℝ) : MeasurableSet (band P l r p) :=
  (hit_closed P p).measurableSet.inter ((measurable ..).prod MeasurableSet.univ)

theorem volume_band {l : ℝ} (hr : 0 ≤ r) (bp : 0 ≤ B) (h : Shape P R d l p B) :
    (tests T R d).real (band P l r p) ≤
      2*(velocities R).real univ ^ 2*r^2*B := by
  let μ := (away T R d).restrict (strip T l r)
  have b : (tests T R d).real (band P l r p) = (μ.prod (pairs R)).real (hit P p) := by
    rw [show μ = (away T R d).restrict (strip T l r) from rfl,Measure.restrict_prod_eq_prod_univ,
      measureReal_restrict_apply (hit_closed P p).measurableSet]
    rfl
  rw [b]
  have e : μ.real univ ≤ 2*r^2*(velocities R).real univ := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact area T R d l hr
  apply le_trans (b:=(μ.real univ * ((velocities R).real univ*B)))
  · apply fibre_bound (hit_closed P p).measurableSet
    filter_upwards [ae_restrict_of_ae (ae_away T R d),ae_restrict_of_ae (ae_space T R d),
      ae_restrict_mem (μ:=away T R d) (measurable T l r)] with y hy hx k
    have m : MeasurableSet (Prod.mk y ⁻¹' hit P p) :=
      (hit_closed P p).measurableSet.preimage (measurable_const.prodMk measurable_id)
    apply fibre_bound m
    filter_upwards [show ∀ᵐ v ∂velocities R, v ∈ ball 0 R from ae_restrict_mem measurableSet_ball] with v hv
    rw [fibre,velocities,measureReal_restrict_apply
      (m.preimage (show Measurable (Prod.mk v : R3 → Pair) by fun_prop))]
    exact h y hy.1 hy.2.1 hy.2.2 hx k.1 v (mem_ball_zero_iff.mp hv).le
  exact (mul_le_mul_of_nonneg_right e (mul_nonneg measureReal_nonneg bp)).trans_eq (by ring)

end
end CoulombR12.Endpoint
