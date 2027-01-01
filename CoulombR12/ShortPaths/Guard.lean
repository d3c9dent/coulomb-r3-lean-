import CoulombR12.FanDetails.Dyadic
import CoulombR12.ScalePaths.Union
import CoulombR12.ScalePaths.Price
import CoulombR3.Section2.FanWord

/-! A symmetric speed restriction lets one condition at any internal vertex, without needing an exceptional input for that vertex. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def guardSpeed (s R : ℝ) (X : ℝ → PhasePoint) :=
  ∀ t ∈ Icc 0 s, ‖(X t).2‖ ≤ R

def met (s b R : ℝ) (X Y : ℝ → PhasePoint) :=
  guardSpeed s R X ∧ guardSpeed s R Y ∧ hits s b X Y

def atom (B : IntervalBackground) (s b R r : ℝ) (X Y : ℝ → PhasePoint) :=
  WTest (Icc 0 s) (FanDetails.C₃ B R) (b/r) r (fun t => (X t).1) (fun t => (X t).2)
    (fun t => (Y t).1) (fun t => (Y t).2)

def light (B : IntervalBackground) (s b R : ℝ) (Q : ι → ℝ) (X Y : ℝ → PhasePoint) :=
  met s b R X Y ∧ ∀ a, atom B s b R (Q a) X Y < ENNReal.ofReal ((b^2)⁻¹)

theorem swap (h : met s b R X Y) : met s b R Y X :=
  ⟨h.2.1,h.1,flip.mp h.2.2⟩

theorem reverse (h : light B s b R Q X Y) : light B s b R Q Y X := by
  refine ⟨swap h.1,?_⟩
  intro a
  rw [atom,WTest_comm]
  exact h.2 a

theorem track (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hR : B.C0 + B.Emax ≤ R)
    (x : Track s b R X) (y : Track s b R Y)
    (hx : Z = X ∨ Z = Y ∨ ∃ z, Z = free B z)
    (g : guardSpeed s R Z) : Track s b R Z := by
  rcases hx with rfl|rfl|⟨z,rfl⟩
  · exact x
  · exact y
  refine ⟨B.hΦ_joint.comp (measurable_id.prodMk measurable_const),free_cont hs.2 z,g,
    fan_characteristic_position_eq B.toVlasovBackground z hs.2,?_⟩
  intro r hr
  have e := (Real.sqrt_pos.mpr hb).trans_le hr.1
  obtain ⟨k,l,u,m,j⟩ := fan_characteristic_time_cells B.toVlasovBackground z hs e hr.2
  exact ⟨k,l,u,m.trans (div_le_div_of_nonneg_right (by linarith [B.hC0]) e.le),j⟩

end
end CoulombR12.ShortPaths
