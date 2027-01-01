import CoulombR12.CutWindow.Cost

/-! Fast readings cost the fourth power of the tolerance divided by the squared speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutWindow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}
open Returns (Force growth growth_one growth_pos)
open scoped Interval
open PinMoment (pin)
attribute [local irreducible] Force.go
variable {P : Density T} {s t r b : ℝ} {x y : PhasePoint}
    {V : Force T} {ve : R3} {D : ℝ}
    (st : s ∈ Icc 0 T) (tt : t ∈ Icc 0 T)
    (qp : 0 < q) (rp : 0 < r) (rq : r ≤ q)

variable (short : |t-s| ≤ step P)
    (impulse : (U.cost+V.cost)*growth P ≤ q/8)

def base (q r : ℝ) := ENNReal.ofReal (q⁻¹*(unitBallVolumeR3*r^3))

include qp rp impulse in
lemma partial_bound (k : Packing P C) (a : 8*r ≤ q) (ve : R3) (R : ℝ) :
    (∫⁻ t : ℝ, roughPinVelocityLaw R {u | (t,ve,u) ∈ lane P U V x y r q}) ≤
      base q r * ENNReal.ofReal (C*(8*r/q)) := by
  let E := {t | ∃ u, (t,ve,u) ∈ lane P U V x y r q}
  refine (lintegral_mono (g:=(toMeasurable volume E).indicator (fun _ => base q r)) ?_).trans ?_
  · intro t
    by_cases z : t ∈ toMeasurable volume E
    · rw [indicator_of_mem z]
      exact slice qp rp _ _ _
    rw [indicator_of_notMem z]
    have e : {u | (t,ve,u) ∈ lane P U V x y r q} = ∅ :=
      eq_empty_of_forall_notMem fun u h => z (subset_toMeasurable _ _ (show t ∈ E from ⟨u,h⟩))
    simp [e]
  rw [lintegral_indicator_const (measurableSet_toMeasurable ..),measure_toMeasurable]
  exact mul_le_mul_right (duration qp rp impulse k a ve) _

include qp rp impulse in
theorem price (k : Packing P C) (h : 8*r ≤ q) (p : 0 < R) (μ : Measure R3)
    [IsProbabilityMeasure μ] :
    FreePin.ref a T R μ (lane P U V x y r q) ≤
      ENNReal.ofReal (8*C*unitBallVolumeR3*r^4/q^2) := by
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total p).trans_lt ENNReal.ofReal_lt_top⟩
  let W := roughPinVelocityLaw R
  have l : FreePin.ref a T R μ ≤ volume.prod (μ.prod W) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  let B := MeasurableEquiv.prodAssoc ⁻¹' lane P U V x y r q
  have m : MeasurableSet B := known.preimage MeasurableEquiv.prodAssoc.measurable
  refine (l _).trans ?_
  rw [←(measurePreserving_prodAssoc volume μ W).measure_preimage known.nullMeasurableSet,
    Measure.prod_apply m,lintegral_prod_symm _ (measurable_measure_prodMk_left m).aemeasurable]
  refine (lintegral_mono (g:=fun _ => base q r * ENNReal.ofReal (C*(8*r/q)))
    (fun ve => partial_bound qp rp impulse k h ve R)).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one,base,←ENNReal.ofReal_mul
    (by positivity [unitBallVolumeR3_nonneg])]
  congr 1
  field_simp

end
end CoulombR12.CutWindow
