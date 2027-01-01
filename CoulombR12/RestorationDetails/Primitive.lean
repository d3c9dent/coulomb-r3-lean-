import CoulombR12.Restore.Travel

/-! Total variation of the primitive is not used in the two-sided comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RestorationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}

open Restoration (phase_nn err_c reach_time stepTime length edge_cross)

/-- Only the oscillation of the primitive enters a transfer in either direction. -/
theorem increments (T : Twin P Q) (fit : duration P Q ≤ B.T)
    {x : Fin n} (h : ∀ t ∈ common P Q, ‖resid B P Q x 0 t‖ ≤ D) :
    residual B P Q x (2*D) := by
  intro s hs t ht
  have z : (0:ℝ) ∈ common P Q := ⟨le_rfl, hs.1.trans hs.2⟩
  have c := bg_cont T fit x
  have add := intervalIntegral.integral_add_adjacent_intervals
    ((c.mono (uIcc_subset_Icc z hs)).intervalIntegrable (μ:=volume))
    ((c.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ:=volume))
  have j : resid B P Q x s t = resid B P Q x 0 t - resid B P Q x 0 s := by
    unfold resid
    rw [← add]
    abel
  rw [j,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h t ht) (h s hs))

theorem move_from_zero (T : Twin P Q) (fit : duration P Q ≤ B.T)
    {x : Fin n} (h : ∀ t ∈ common P Q, ‖resid B P Q x 0 t‖ ≤ D)
    (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    err P Q x t₀ ≤ Real.exp (rate B*|t₀-s|)*(err P Q x s + 2*D) :=
  Restore.transfer T fit (mul_nonneg (by norm_num) ((norm_nonneg _).trans (h _ hs)))
    (increments T fit h) hs ht

/-- The two field increments with a common base, and the change of base. -/
theorem paired_field (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (h : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ C*R)
    (y : Stays P Q j₀ Y) (hu : u ∈ common P Q) :
    ‖bg B P Q i₀ u - bg B P Q j₀ u‖ ≤
      B.L0 * ‖dy P Q i₀ j₀ u‖ + B.L0 * C * R * Y := by
  rw [split_field,edge_eq,mul_assoc B.L0 C]
  exact (norm_add_le ..).trans
    (add_le_add (inc_lip B u _ _ _) (shift_price cur fit h hu (y.x hu)))

end
end CoulombR12.RestorationDetails
