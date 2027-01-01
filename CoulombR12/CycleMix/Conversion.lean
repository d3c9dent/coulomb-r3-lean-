import CoulombR12.CycleMix.Trace

/-! Conversion between the height and physical weight of an isolated edge without replacing the graph weight. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

namespace History
variable (x : History D w b₀ Λ d M P) (y : History D w b₀ Λ d M P')
include x

theorem to_mass (i : Isolated B p b₀.ε) :
    Dates.mass B b₀ p ≤ cost P.N * (primary p / p.initialScale) := by
  have z := x.data.cert _ i
  obtain ⟨F,h,_⟩ := z
  have c : pulseAmp P.N (impact p) p.initialScale = primary p / p.initialScale := by
    have e : primary p = F.Dscale := by rw [F.peak_eq,h]; rfl
    rw [e,F.Dscale_eq,h,mul_div_cancel_left₀ _ (x.data.setup.pos p).ne']
    unfold Profile.Wscale
    rw [h]
    rfl
  have r := Dates.mass_upper b₀ x.data.setup.n₃ (x.data.cert p i)
  rw [c] at r
  exact r.trans (mul_le_mul_of_nonneg_right x.cash.up
    (div_pos (show 0 < primary p from (Marks.trace x.data.setup.h0 p).hpos
      (Marks.trace x.data.setup.h0 p).first_mem) (x.data.setup.pos p)).le)

theorem from_mass (i : Isolated B p b₀.ε) :
    primary p ≤ cost P.N * p.initialScale * Dates.mass B b₀ p := by
  let := (x.data.setup.omega B b₀ p).finite
  have m : 0 ≤ Dates.mass B b₀ p := measureReal_nonneg
  have r := x.data.setup.pos p
  have h : (b₀.A*Real.log P.N)⁻¹ * (D.lower * (primary p / p.initialScale)) ≤
      Dates.mass B b₀ p :=
    (Outer.root_mass b₀ x.data.setup (x.data.cert _ i)).trans (measureReal_mono (subset_univ _))
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le x.cash.strength),← le_div_iff₀' D.lp,
    div_le_iff₀ r] at h
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.cash.low r.le) m))
  ring

end History

end
end CoulombR12.CycleMix
