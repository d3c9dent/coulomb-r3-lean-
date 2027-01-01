import CoulombR12.PinDensity.Law
import CoulombR12.PinDensity.Motion

/-! The radial scale cancels after the finite-time Kepler change of variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinDensity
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

open Returns (Threshold returnCondition Weights Buffered)
open MarkPins (enlarged)
open Marks (wide)
variable {W : Weights} {F : FlowData a T} {S : Threshold W (Initial.law F.extended)}
    {G : Graph.Settings} {q τ ξ ρ δ h : ℝ} {J : Set PhasePoint}

open TreeVolume (infR spanR)
open Volume (separateFactor)

def Light (w : Coordinates.Range) (cal : Calibration B) (G : Graph.Settings) (τ N : ℝ) :=
  infR B w.β / N ≤ 1 ∧
    (8*cal.Cq*growth G.Tbar B.T (infR B w.β) (spanR B w.β)) *
      (2*unitBallVolumeR3) * Real.log N ^ 2 ≤ N^τ ∧ 8/cal.lower ≤ N^τ

lemma light (w : Coordinates.Range) (cal : Calibration B) (G : Graph.Settings) (tp : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, Light w cal G τ N := by
  have cp := zero_lt_one.trans_le cal.cq
  have gp := growth_pos G.tp B.hT (TreeVolume.boundsR B w.β).1 (infR B w.β)
  filter_upwards [PinMoment.log_budget tp (show 0 ≤
    (8*cal.Cq*growth G.Tbar B.T (infR B w.β) (spanR B w.β)) *
      (2*unitBallVolumeR3) by positivity [unitBallVolumeR3_nonneg]) 2,
    PinMoment.log_budget tp (show 0 ≤ 8/cal.lower by positivity [cal.lp]) 0,
    eventually_ge_atTop (infR B w.β)] with N e h l
  have np := (TreeVolume.boundsR B w.β).2.trans_le l
  refine ⟨(div_le_one np).mpr l,?_,?_⟩
  · simpa using e
  simpa using h

lemma density_price (np : 0 < N) (qp : 0 < q) (pp : 0 < p)
    (l : Light w cal G τ N) :
    ENNReal.ofReal (8*cal.Cq*growth G.Tbar B.T (infR B w.β) (spanR B w.β) *
       Real.log N ^ 2 / (p^3*q)) *
    ENNReal.ofReal (2*unitBallVolumeR3*(p*N^τ)^3 * (N^τ*q*wide N ρ q ^ 2)) ≤
    ENNReal.ofReal (N^(-1+2*ρ+5*τ)/q) := by
  have cp := zero_lt_one.trans_le cal.cq
  have gp := growth_pos G.tp B.hT (TreeVolume.boundsR B w.β).1 (infR B w.β)
  rw [←ENNReal.ofReal_mul (by positivity), Initial.wide_sq np qp]
  apply ENNReal.ofReal_le_ofReal
  have e := mul_le_mul_of_nonneg_right l.2.1
    (show 0 ≤ (N^τ)^4 * N^(-1+2*ρ)/q by positivity)
  rw [Real.rpow_add np (-1+2*ρ),mul_comm (5:ℝ),Real.rpow_mul np.le,
    show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  convert e using 1 <;> field_simp

lemma discount (nn : 3 ≤ N) (qp : 0 < q) (hp : 0 < h) (l : Light w cal G τ N)
    (k : N^ξ ≤ 2*h) :
    FullMark.inverse B G N q *
      (ENNReal.ofReal (separateFactor cal G N h) *
       (TreeVolume.factor N G.A * ENNReal.ofReal (N^(-1+2*ρ+5*τ)/q))) ≤
    ENNReal.ofReal (N^(-1+2*ρ+6*τ-ξ)) := by
  have np : 0 < N := by linarith
  have lp := log_pos_of_three_le nn
  have z := cal.lp
  have a := G.ap
  rw [FullMark.inverse,TreeVolume.factor,←ENNReal.ofReal_mul
    (show 0 ≤ (G.A*Real.log N)⁻¹ by positivity),
    ←ENNReal.ofReal_mul (Volume.separate_pos cal G nn hp).le,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -1+2*ρ+6*τ-ξ = (-1+2*ρ+5*τ)+τ-ξ by ring,Real.rpow_sub np,Real.rpow_add np (-1+2*ρ+5*τ) τ]
  calc
    _ = N^(-1+2*ρ+5*τ) * (8/cal.lower) / (2*h) := by unfold separateFactor;field_simp;ring
    _ ≤ _ := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left l.2.2 (by positivity))
        (by positivity) k

end
end CoulombR12.PinDensity
