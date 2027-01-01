import CoulombR12.IntervalAnchor.AnchorEnvelope
import CoulombR12.IntervalAnchor.AnchorFollowing
import CoulombR12.IntervalAnchor.AnchorTransport
import CoulombR12.IntervalAnchor.AnchorTree
import CoulombR12.IntervalAnchor.AnchorUniform
import CoulombR12.IntervalAnchor.AnchorWeights
import CoulombR12.IntervalAnchor.KickTransfer
import CoulombR12.IntervalAnchor.SpeedAdvance
import CoulombR3.Section3.AnchorAccurate
import CoulombR12.Restore.Subtract
import CoulombR12.Angles.Uniform

/-! A common estimate at the measured time for both high and low anchor peaks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

/-- A uniform profile together with the two unmarked controls. The near
choice of time need only be imposed when the peak is greater than one.
In particular any positive power threshold below one suffices. -/
structure Peak (cal : Calibration B.toVlasovBackground) (e : LocalEdge P)
    (F : Profile P e.left e.right) (M δ s : ℝ) : Prop where
  speed : F.Q = e.initialScale
  c : F.c = cal.c
  cq : F.Cq = cal.Cq
  stop : F.stop = B.T
  lag : F.lag = Passages.cell B.T B.L0
  deflection : pulseTheta P.N F.p F.Q ≤ cal.theta
  second : F.ss ≤ 1
  product : F.Dscale * F.ss ≤ P.N^δ
  mp : 0 ≤ M
  date : s ∈ Icc 0 P.t₁
  choice : 1 < F.Dscale → |s-F.tau| ≤ M*F.h

lemma Peak.fit (h : Peak cal e F M δ s) : P.t₁ ≤ B.T := F.law.st.trans_eq h.stop

lemma Peak.k2 (h : Peak cal e F M δ s) : F.K₂ = cal.K2 := by
  unfold Profile.K₂ Calibration.K2
  rw [h.lag,h.stop,h.c]

lemma Peak.k3 (h : Peak cal e F M δ s) : F.K₃ = cal.K3 := by
  unfold Profile.K₃ Calibration.K3
  rw [h.lag,h.stop,h.c]

lemma Peak.weak (h : Peak cal e F M δ s) :
    |s-F.tau| * F.Dscale ≤ 1 + M*cal.theta := by
  have m := h.mp
  have t := cal.tp
  rcases le_or_gt F.Dscale 1 with l|l
  · exact ((mul_le_of_le_one_left F.Dscale_pos.le (durationOnInterval (B:=B) (Icc_subset_Icc_right h.fit F.htau)
      (Icc_subset_Icc_right h.fit h.date))).trans l).trans (le_add_of_nonneg_right
      (by positivity))
  refine (mul_le_mul_of_nonneg_right (h.choice l) F.Dscale_pos.le).trans ?_
  have eq : F.h*F.Dscale = pulseTheta P.N F.p F.Q := by
    have pn := F.p_pos
    have q := F.hQ
    have n := P.hN
    unfold Profile.h Profile.Dscale pulseTheta
    field_simp
  rw [mul_assoc,eq]
  exact (mul_le_mul_of_nonneg_left h.deflection m).trans (le_add_of_nonneg_left zero_le_one)

def cost (cal : Calibration B.toVlasovBackground) (M : ℝ) :=
  B.L0 + 36 * (((cal.c^3)⁻¹*cal.theta + B.T*cal.K3) + (1+M*cal.theta)*cal.K3)

lemma cost_nn (cal : Calibration B.toVlasovBackground) (mp : 0 ≤ M) :
    0 ≤ cost cal M := by
  unfold cost
  positivity [B.hL0,B.hT,cal.cp,cal.tp,cal.pos3]

end
end CoulombR12.AnchorFlight
