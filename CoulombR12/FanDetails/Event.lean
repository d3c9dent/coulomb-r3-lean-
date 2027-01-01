import CoulombR12.Fan.One
import CoulombR3.Section1.ProbeFubini

/-! Closed event with radius 4b, integrated over the full initial law including the support reduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
set_option synthInstance.maxSize 8192

open scoped Initial
variable {B : IntervalBackground} {s b R : ℝ} {X : ℝ → PhasePoint}

def event (B : IntervalBackground) (s b : ℝ) (X : ℝ → PhasePoint) :=
  {z | ∃ t ∈ Icc 0 s, fanHitScore b (X t) (free B z t) ≤ 4*b}

def C₃ (B : IntervalBackground) (R : ℝ) := 2 * ((10+2*R)+3+B.Emax)

def test (B : IntervalBackground) (s b R : ℝ) (X : ℝ → PhasePoint) (Q : ℝ) :=
  fanEdgeTest B.toVlasovBackground (fun t => (X t).1) (fun t => (X t).2) s b Q (C₃ B R)

def low {ι : Type} (B : IntervalBackground) (s b R : ℝ) (X : ℝ → PhasePoint) (Q : ι → ℝ) :=
  event B s b X ∩ {z | ∀ a, test B s b R X (Q a) z < ENNReal.ofReal ((b^2)⁻¹)}

lemma localized (B : IntervalBackground) (U : Set PhasePoint) :
    (Initial.law B).real U = (Initial.law B).real (U ∩ {z | supported B z}) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [phaseDensity_support_ae B.toVlasovBackground
    (show (0:ℝ) ∈ Icc 0 B.T from ⟨le_rfl,B.hT.le⟩)] with z hz
  exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩

theorem ordinary (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R) (h : Track s b R X)
    (hb : 0 < b) (hb1 : b ≤ 1) :
    (Initial.law B).real (event B s b X) ≤ 2 * unitCost B R * b^2 := by
  rw [localized]
  have hb' : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb1
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  refine le_trans (estimate hs hR h hb zero_lt_one le_rfl hb' ?_) ?_
  · rintro z ⟨⟨t,ht,hw⟩,hz⟩
    exact ⟨hz,t,ht,min_le_left ..,by linarith⟩
  have hp := unitCost_nn B rn
  calc
    _ ≤ unitCost B R * b^2 * (1+1^2) := by gcongr
    _ = _ := by ring

end
end CoulombR12.FanDetails
