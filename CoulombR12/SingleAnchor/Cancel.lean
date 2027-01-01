import CoulombR12.SingleAnchor.Perturb

/-! Recover the two absolute residuals from the relative estimate, retaining the initial error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

lemma cancel (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y)
    (z : Stays P Q j₀ Y) (ne : i₀ ≠ j₀)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (ln : 0 ≤ L) (low : CellControl B T s(i₀,j₀) L C)
    (rad : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ R)
    {ℓ : ℝ} (hl : ℓ ∈ common P Q) (mm : M ≤ M₁) (start : distE P Q i₀ j₀ ℓ + 2*M ≤ 2*M₁)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖resid B P Q i₀ s u‖ ≤ slowFee B L C R M₁ Y := by
  let X := slowNorm B L C R M₁ Y
  have val (r) (hr : r ∈ common P Q) : distE P Q i₀ j₀ r ≤ X := by
    exact nearby cur fit ln c ne low rad a m z h h' hl start hr
  have rp := (norm_nonneg _).trans (rad s hs)
  have vx (r) (hr : r ∈ common P Q) : ‖dw P Q i₀ j₀ r‖ ≤ X :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (val r hr)
  have xp := (norm_nonneg _).trans (vx s hs)
  have lp := B.hL0
  let D := B.L0 * R*Y
  have dp : 0 ≤ D := by unfold D; positivity
  have sl : ‖∫ r in s..u, bg B P Q i₀ r - bg B P Q j₀ r‖ ≤ B.L0*X+D := by
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (apart (fit.trans B.hT_le_one) hs hu))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have ar := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr)
    rw [split_field]
    apply (norm_add_le ..).trans
    refine add_le_add ?_ (shift_price cur fit rad ar (z.x ar))
    apply le_trans (inc_lip B r _ _ _)
    rw [← edge_eq]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans (val r ar)) lp
  have x := uIcc_subset_Icc hs hu
  rw [intervalIntegral.integral_sub ((bg_cont T fit i₀).mono x).intervalIntegrable
    ((bg_cont T fit j₀).mono x).intervalIntegrable] at sl

  have q : ‖resid B P Q i₀ s u - resid B P Q j₀ s u‖ ≤ (2+B.L0)*X+D := by
    have eq : resid B P Q i₀ s u - resid B P Q j₀ s u =
        dw P Q i₀ j₀ u - dw P Q i₀ j₀ s -
        ((∫ r in s..u, bg B P Q i₀ r) - ∫ r in s..u, bg B P Q j₀ r) := by
      unfold dw resid; abel
    rw [eq]
    refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
      (add_le_add (vx u hu) (vx s hs))) sl).trans ?_)
    linarith
  have r := h' s hs u hu
  rw [show kick P Q j₀ i₀ = fun r => -kick P Q i₀ j₀ r from funext (fun _ => swap),
    intervalIntegral.integral_neg] at r
  have g := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (h s hs u hu) r)) q)
  rw [show ∀ a b c : R3, a-b+(c- -b)+(a-c) = (2:ℝ) • a by
    intro a b c; rw [two_smul]; abel, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at g
  change _ ≤ M₁+(2+B.L0)*X+D
  linarith only [g,mm,dp,mul_nonneg (show 0 ≤ 2+B.L0 by positivity) xp]

end
end CoulombR12.SingleAnchor
