import CoulombR12.OrdinaryCost.Box

/-! Use the time length or the speed mass when discarding the second hit. -/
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

open Coordinates.Range (Branch)
open TreeVolume (Ed infR spanR boundsR)
open Volume (tagged paired laws)
variable {H : Full n} {br : Branch H} {L : Volume.Shell br} {j : Ed br} {v : ℝ}
    {J : Set (Sym2 (Fin n))}
    {Y : Set (PhasePoint × RoughPin)} {b : ℝ≥0∞}
    {J₁ : Set PhasePoint} (nn : 3 ≤ (n:ℝ)) (fl : 1 ≤ G.A * Real.log n)
    (off : ¬tagged J br j) (f : j.val ∈ br.order.forest.edgeSet) (out : ¬paired br j)
    (l : Light w cal G τ n) (qp : 0 < q) (hp : 0 < h)

variable {t l₁ D : ℝ}

lemma crude (nn : 1 ≤ N) (rp : 0 ≤ R) (pp : 0 < p) (qp : 0 < q) (_cp : 0 ≤ C)
    (dp : 0 ≤ D) (lp : 0 ≤ l₁) (tp : 0 ≤ τ)
    (limit : cost R C D ≤ N^τ) (saving : l₁*q^2 ≤ wide N ρ q ^ 2) :
    ball R R*(D*l₁)*ball (C*p) (C*q) ≤
      2*unitBallVolumeR3*(p*N^τ)^3 * (N^τ*q*wide N ρ q ^ 2) := by
  have np := zero_lt_one.trans_le nn
  have ub := unitBallVolumeR3_nonneg
  calc
    _ = unitBallVolumeR3*p^3 * (cost R C D*q*(l₁*q^2)) := by unfold cost ball;ring
    _ ≤ 2*unitBallVolumeR3*(p*N^τ)^3 * (N^τ*q*wide N ρ q ^ 2) := by
      have cp₁ : 0 ≤ cost R C D := by unfold cost ball; positivity
      have bp : unitBallVolumeR3 ≤ 2*unitBallVolumeR3 := by linarith
      have pp₁ := le_mul_of_one_le_right pp.le (Real.one_le_rpow nn tp)
      gcongr

include nn fl l f off out qp in
lemma box_price (rp : 0 ≤ R) (pp : 0 < p) (cp : 0 ≤ C) (dp : 0 ≤ D)
    {a₁ : ℝ} (lp : 0 ≤ a₁) (ht : t-s ≤ D*a₁) (tp : 0 ≤ τ)
    (limit : cost R C D ≤ (n:ℝ)^τ) (saving : a₁*q^2 ≤ wide n ρ q ^ 2)
    (mins : ∀ y ∈ Y, p / 2 ≤ ‖(pre y.2).2.1‖ ∧ q/cal.Cq ≤ scale n (pre y.2).2)
    (sub : ∀ y ∈ Y, Box R (C*p) (C*q) s t y) :
    (volume.prod (laws w cal G v L J j)) Y ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+5*τ)/q) := by
  have d := joint (v:=v) (L:=L) nn fl off f out l qp pp mins
  have a := box rp (mul_nonneg cp pp.le) (mul_nonneg cp qp.le) ht (mul_nonneg dp lp) sub
  have b := crude (by linarith) rp pp qp cp dp lp tp limit saving
  exact (d.trans (mul_le_mul_right (a.trans (ENNReal.ofReal_le_ofReal b)) _)).trans
    (PinDensity.density_price (by linarith) qp pp l)

end
end CoulombR12.OrdinaryCost
