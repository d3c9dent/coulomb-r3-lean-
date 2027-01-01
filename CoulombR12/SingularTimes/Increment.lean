import CoulombR12.SingularTimes.Leg
import CoulombR3.Section2.RoughCutUniform

/-! The time increment for velocity derivatives of actual translated trajectories, with an integrable force on each leg. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

variable {F : RoughSpatialField}

def response (k : RoughActualCut F a b) (v : R3) (t : ℝ) : Mat :=
  fderiv ℝ (fun u => (k.parent u t).1) v

def speed (k : RoughActualCut F a b) (v : R3) (t : ℝ) : Mat :=
  fderiv ℝ (fun u => (k.parent u t).2) v

theorem increment (k : RoughActualCut F a b) (v : R3)
    (hd : ∀ t ∈ Icc a b, HasFDerivAt (fun u => (k.parent u t).1) (B t) v ∧
      HasFDerivAt (fun u => (k.parent u t).2) (V t) v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : R3) :
    B t x - B s x = ∫ u in s..t, V u x := by
  let inj := ContinuousLinearMap.inr ℝ R3 R3
  have hentry : HasFDerivAt k.firstPhase inj v := by
    have hx : HasFDerivAt (fun _ : R3 => k.entryPhase.1) 0 v := hasFDerivAt_const (𝕜 := ℝ) _ v
    exact hx.prodMk ((hasFDerivAt_id v).const_add k.entryPhase.2)
  obtain ⟨V₁,_,_,hd₁,_⟩ := F.flow_variational k.entryTime_mem k.firstForce_int (k.firstPhase v)
  let W := (V₁ k.bridgeTime).comp inj
  have hBridge : HasFDerivAt k.bridgePhase W v :=
    ((hd₁ k.bridgeTime k.bridgeTime_mem).comp v hentry).add_const k.bridgeOffset
  obtain ⟨V₂,hc₂,he₂,hd₂,_⟩ := F.flow_variational k.bridgeTime_mem k.bridgeForce_int (k.bridgePhase v)
  have comp (z) (hz : z ∈ Icc a b) : (B z x, V z x) = V₂ z (W x) :=
    congrArg (fun f : R3 →L[ℝ] PhasePoint => f x)
      (((hd z hz).1.prodMk (hd z hz).2).unique ((hd₂ z hz).comp v hBridge))
  have e := rough_variational_apply k.bridgeTime_mem (zero_le_one.trans (le_max_left 1 F.lip))
    (F.phaseLinear_aestronglyMeasurable ((F.flow k.bridgeTime_mem k.bridgeForce_int).continuousOn _))
    (fun r _ => F.phaseLinear_bound r _) hc₂ he₂ (W x)
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  have d := congrArg fst (e.2 s hs t ht)
  rw [map_sub,←fst.intervalIntegral_comp_comm
    (e.1.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable,←comp _ ht,←comp _ hs] at d
  refine d.trans (intervalIntegral.integral_congr ?_)
  intro z hz
  exact (congrArg Prod.snd (comp _ (uIcc_subset_Icc hs ht hz))).symm

end
end CoulombR12.SingularTimes
