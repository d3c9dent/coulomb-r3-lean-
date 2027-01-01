import CoulombR12.OrdinaryCost.Capacity

/-! Estimate the phase volume for a moving core with either direction of travel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OrdinaryCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}
open PinDensity (transport duration duration_meas scaleP scale_pos Light Reading growth)
open Returns (Threshold returnCondition Weights Buffered)
open MarkPins (enlarged)
open Marks (wide)
variable {W : Weights} {F : FlowData a T} {S : Threshold W (Initial.law F.extended)}
    {G : Graph.Settings} {q τ ξ ρ δ h : ℝ} {J : Set PhasePoint}

open KeplerVolume (Admits phase_volume)
variable {Y : Set (PhasePoint × RoughPin)}

lemma motion (cap : Capacity F J A C M τ n) (nn : 1 ≤ (n:ℝ)) (qp : 0 < q)
    (pp : 0 < p)
    (pl : (n:ℝ)^(-(1:ℝ)) ≤ wide n ρ q) (pu : wide n ρ q ≤ (n:ℝ)^(-τ))
    (f : ∀ x ∈ Y, transport F J A C M n p q ρ τ x) :
    volume Y ≤ ENNReal.ofReal (2*unitBallVolumeR3*(p*(n:ℝ)^τ)^3 *
        ((n:ℝ)^τ*q*wide n ρ q ^ 2)) := by
  let Z := {z | JumpPin.Launch F J (wide n ρ q) q C M A z}
  let E := fun b => {x | Admits F n (duration T (radius n q/q) b) (p*(n:ℝ)^τ) Z x}
  have sub : Y ⊆ E false ∪ E true := by
    intro x hx
    obtain ⟨b,i⟩ := f x hx
    cases b
    · exact Or.inl i
    exact Or.inr i
  have est := cap q _ qp pl pu
  have np := zero_lt_one.trans_le nn
  have j (b : Bool) : volume (E b) ≤ ENNReal.ofReal (unitBallVolumeR3*(p*(n:ℝ)^τ)^3) *
      ENNReal.ofReal ((n:ℝ)^τ*q*wide n ρ q ^ 2) := by
    apply (phase_volume (F:=F) (N:=(n:ℝ)) (U:=Z) (r:=p*(n:ℝ)^τ)
      (duration_meas T (radius n q/q) b) (R:=E b) (fun _ i => i)).trans
    rw [IntervalBackground.volume_closedBall_R3 _ (by positivity)]
    exact mul_le_mul_right est _
  apply ((measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add (j false) (j true)))).trans_eq
  rw [←two_mul,show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
    ←ENNReal.ofReal_mul (show 0 ≤ unitBallVolumeR3*(p*(n:ℝ)^τ)^3 by
      positivity [unitBallVolumeR3_nonneg]),←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end
end CoulombR12.OrdinaryCost
