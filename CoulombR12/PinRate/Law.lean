import CoulombR12.PinRate.Bridge
import CoulombR12.PinRate.Free
import CoulombR12.RelativeDate.Test

/-! One density for a whole dyadic box on either kind of ordinary edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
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

def density (N p Q τ : ℝ) := ENNReal.ofReal (N^τ/(p^3*Q))

lemma Light.law (li : Light w B A n τ) (vp : 0 ≤ v)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (pp : 0 < p) (qp : 0 < Q) (sh : Volume.Shell br)
    (h : ∀ y ∈ Y, -1 ≤ y.2.1 ∧ p/2 ≤ width n y.2 ∧ Q/2 ≤ scale n y.2) :
    (volume.prod (laws w cal A v sh J j)) Y ≤ density n p Q τ * volume Y := by
  unfold laws Volume.law
  rw [prod_withDensity_right (Volume.tariff_meas ..),Volume.clock,ite_eq_right out,
    ←Measure.volume_eq_prod,←Measure.volume_eq_prod]
  apply PinDensity.dominated ((Volume.tariff_meas ..).comp measurable_snd)
  intro y m
  obtain ⟨l,x,z⟩ := h y m
  have nn : 1 ≤ (n:ℝ) := by linarith [li.nn]
  have hr := boundsR B w.β
  have pos : 0 ≤ p^3*Q := by positivity
  simp only [Function.comp_apply,Volume.tariff,out,off,↓reduceIte,Volume.ordinary]
  split
  · exact (bridge_cost (a:=A.Tbar) (T:=B.T) nn li.lg vp hr.1 l pp qp x z).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right li.bridge pos))
  exact (free_cost li.nn hr.2 hr.1 B.hT A.tp li.le li.tiny li.fac l pp qp x z).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right li.free pos))

end
end CoulombR12.PinRate
