import CoulombR12.TwoUpper.Uniform

/-! Physical dyadic bins for radii and clipped speeds, including the entire restored cube. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint} {i : PairBin n}
    {U : Full n} {r : Route w U} {g : Mount r}

/-- Use upper endpoints, clipping at the phase cap and at one
respectively. The number of bins is unchanged. -/
def p (R : ℝ) (i : PairBin n) := min R (2*Spread.px i)
def q (i : PairBin n) := min 1 (2*Spread.qx i)

lemma select {c a₀ T : ℝ} (m : Spread.Sample n c R T a₀ t)
    (b : y ∈ FreePin.phase n c R) :
    ∃ i : PairBin n, TwoFee.Bin n y (p R i) (q i) := by
  have b₀ := Spread.physical_mark m.big m.rad m.min b
  have e := m.big
  have n₀ : 1 ≤ (n:ℝ) := by linarith
  have n₁ : R ≤ (n:ℝ)^(3:ℝ) := le_trans (b:=Spread.tall R)
    (by unfold Spread.tall; nlinarith [m.rad]) m.fits
  obtain ⟨i,l,u⟩ := Spread.locate n₀
    (show Spread.Limited n ‖y.1‖ from ⟨m.csmall.trans b.1,b.2.1.trans n₁⟩)
  obtain ⟨j,x,z⟩ := Spread.locate n₀
    (show Spread.Limited n (TreeVolume.scale n y) from
      ⟨(Real.rpow_le_rpow_of_exponent_le n₀ (show (-3:ℝ) ≤ -(1/3:ℝ) by norm_num)).trans b₀.low,
        b₀.q1.trans (m.rad.trans n₁)⟩)
  exact ⟨(i,j),le_min b₀.max u,(min_le_right ..).trans (mul_le_mul_of_nonneg_left l (by norm_num)),le_min b₀.q1 z,(min_le_right ..).trans
    (mul_le_mul_of_nonneg_left x (by norm_num))⟩

lemma radius (m : TreeVolume.Mark n R y) (l : TwoFee.Bin n y (p R i) (q i)) :
    p R i ≤ (R+2)*q i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l.q₁ (by linarith [m.rad]))
  unfold TreeVolume.scale FreePin.q
  rw [mul_min_of_nonneg _ _ (by linarith [m.rad] : 0 ≤ R+2),mul_one]
  refine le_min ((min_le_left ..).trans (by linarith)) (l.p₂.trans ?_)
  apply mul_le_mul (by linarith [m.rad])
  · exact le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  · exact norm_nonneg _
  linarith [m.rad]

lemma cube (m : TreeVolume.Mark n R y) (c : D ≤ 1/18) :
    boxScaleP0 n D ≤ TreeVolume.scale n y := by
  have pp := m.npos
  rw [boxScaleP0,← Real.rpow_add pp]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [m.big] : 1 ≤ (n:ℝ))
    (show -(1/2:ℝ)+3*D ≤ -(1/3:ℝ) by linarith)).trans m.low

end
end CoulombR12.TwoScales
