import CoulombR12.ElasticVolume.Seed

/-! The price of both clock orientations is expressed in the same units as the ordinary two-visit price. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Background
open TreeVolume (pre)
open KeplerVolume (Sample before before_vol left right shift drift return_vol shift_vol group group_vol
  unshear state tendsto_run transfer clock)
open Returns (Seed Threshold Weights)
open DatedPin (Pin)
variable {a T s t N p r d R q τ h α M : ℝ} {n : ℕ}
    {F : FlowData a T} {D : ℝ → ℝ} {Y : Set Sample} {U : Set Seed} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
attribute [local irreducible] Density.move KeplerVolume.run

open Passages (radius)
open Passages.Marks (wide)
open PinDensity (duration duration_meas)
variable {ρ : ℝ}

def covers (T N p q τ : ℝ) (U : Set Seed) (x : Sample) :=
  ∃ b : Bool, Admits N (duration T (radius N q / q) b) (p*N^τ) U x

lemma motion (nn : 1 ≤ (n:ℝ)) (qp : 0 < q)
    (pp : 0 < p) (tp : 0 ≤ τ) (ru : -α/3 ≤ -1+2*ρ)
    (cap : volume U ≤ ENNReal.ofReal ((n:ℝ)^(-α/3)))
    (f : ∀ x ∈ Y, covers T n p q τ U x) :
    volume Y ≤ ENNReal.ofReal (2*unitBallVolumeR3*(p*(n:ℝ)^τ)^3 *
        ((n:ℝ)^τ*q*wide n ρ q ^ 2)) := by
  let Z := U
  let E := fun b => {x | Admits n (duration T (radius n q/q) b) (p*(n:ℝ)^τ) Z x}
  have sub : Y ⊆ E false ∪ E true := by
    intro x hx
    obtain ⟨b,i⟩ := f x hx
    cases b
    · exact Or.inl i
    exact Or.inr i
  have np := zero_lt_one.trans_le nn
  have est : volume Z ≤ ENNReal.ofReal ((n:ℝ)^τ*q*wide n ρ q^2) := by
    apply cap.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Initial.wide_sq np qp,mul_assoc,mul_div_cancel₀ _ qp.ne',←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  have j (b : Bool) : volume (E b) ≤ ENNReal.ofReal (unitBallVolumeR3*(p*(n:ℝ)^τ)^3) *
      ENNReal.ofReal ((n:ℝ)^τ*q*wide n ρ q ^ 2) := by
    apply (phase_volume (N:=(n:ℝ)) (U:=Z) (r:=p*(n:ℝ)^τ)
      (duration_meas T (radius n q/q) b) (Y:=E b) (fun _ i => i)).trans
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
end CoulombR12.ElasticVolume
