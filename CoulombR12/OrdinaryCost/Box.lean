import CoulombR12.OrdinaryCost.Law

/-! Mass of a speed and position box, including negative dates through a shear of determinant one. -/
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

open Initial (rectangle)
open IntervalBackground (volume_closedBall_R3)
variable {Y : Set (PhasePoint × RoughPin)} {t l H D : ℝ}

structure Box (R p q s t : ℝ) (y : PhasePoint × RoughPin) : Prop where
  root : ‖y.1‖ ≤ R
  date : y.2.1 ∈ Icc s t
  loc : ‖(pre y.2).2.1‖ ≤ p
  vel : ‖(pre y.2).2.2‖ ≤ q

def ball (r v : ℝ) := unitBallVolumeR3*r^3 * (unitBallVolumeR3*v^3)

lemma rect (rp : 0 ≤ r) (vp : 0 ≤ u) :
    volume (rectangle 0 r u) = ENNReal.ofReal (ball r u) := by
  rw [rectangle,Measure.volume_eq_prod,Measure.prod_prod,
    volume_closedBall_R3 _ rp,volume_closedBall_R3 _ vp,
    ←ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg]),ball]

lemma box (rp : 0 ≤ R) (pp : 0 ≤ p) (qp : 0 ≤ q) (ht : t-s ≤ l) (lp : 0 ≤ l)
    (f : ∀ y ∈ Y, Box R p q s t y) :
    volume Y ≤ ENNReal.ofReal (ball R R*l*ball p q) := by
  let V := rectangle 0 R R ×ˢ (Icc s t ×ˢ rectangle 0 p q)
  have sub : Y ⊆ KeplerVolume.unshear ⁻¹' V := by
    intro y m
    have h := f y m
    have a := h.root
    rw [Prod.norm_def,max_le_iff] at a
    exact ⟨⟨mem_closedBall_zero_iff.mpr a.1,mem_closedBall_zero_iff.mpr a.2⟩,h.date,
      mem_closedBall_zero_iff.mpr h.loc,mem_closedBall_zero_iff.mpr h.vel⟩
  refine (measure_mono sub).trans ((KeplerVolume.unshear_vol.measure_preimage_le V).trans ?_)
  unfold V
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod (α:=ℝ),
    Measure.prod_prod,Real.volume_Icc,rect rp rp,rect pp qp,←mul_assoc,
    ←ENNReal.ofReal_mul (by unfold ball; positivity [unitBallVolumeR3_nonneg])]
  rw [ENNReal.ofReal_mul (show 0 ≤ ball R R*l by unfold ball; positivity [unitBallVolumeR3_nonneg])]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht
    (by unfold ball; positivity [unitBallVolumeR3_nonneg]))) _

def cost (R C D : ℝ) := ball R R * D * unitBallVolumeR3 * C^6

lemma modest (R C D : ℝ) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, cost R C D ≤ (n:ℝ)^τ :=
  ((tendsto_rpow_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop _)

end
end CoulombR12.OrdinaryCost
