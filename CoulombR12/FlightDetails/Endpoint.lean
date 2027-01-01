import CoulombR12.FlightDetails.Small

/-! The one-sided affine variation rules out a response below epsilon times the available extension h. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (Nonnegative Arc score splice)
open Variation (Flight line line_arc slope at_left at_right cost cost_nn)
variable {f u j : ℝ → R3} {h : ℝ}

open Returns (growth growth_pos)

/-- One-sided extension in the proof after (D). Both constants precede
the flight, and the test is available for every h up to the cap. -/
theorem one_side (P : Density T) (tn : 0 ≤ T) (dp : 0 < d) :
    ∃ ε h₀ : ℝ, 0 < ε ∧ 0 < h₀ ∧
      ∀ {a b S h : ℝ} {f u j : ℝ → R3}, Flight P f u j a b →
        d ≤ b-a → ‖u a‖ = 1 → S ≤ T → Nonnegative P S →
        0 < h → h ≤ h₀ → b+h ≤ S → ε*h < ‖f b‖ := by
  obtain ⟨ε,h₀,ep,el,hp,hl,hv,hq⟩ := small_constants P tn d
  refine ⟨ε,h₀,ep,hp,?_⟩
  intro a b S h f u j F len n st q p e l
  by_contra! small
  have gp := growth_pos P
  have uB := F.hi
  have lo := F.lo
  rw [n,mul_one] at uB
  rw [n] at lo
  have ug : (growth P)⁻¹ ≤ ‖u b‖ := by
    rw [inv_eq_one_div,div_le_iff₀ gp,mul_comm]
    rw [mul_max_of_nonneg _ _ gp.le] at lo
    refine (le_max_iff.mp lo).resolve_left ?_
    have k := small.trans (mul_le_of_le_one_right ep.le (e.trans hl))
    exact not_le.mpr ((mul_le_mul_of_nonneg_left k gp.le).trans_lt
      ((mul_comm _ _).trans_lt hv))
  have cost := affine_error F p.le (l.trans st) dp len (e.trans hl) el small _ uB
  have cp : 0 ≤ budget P d (growth P) := add_nonneg
    (mul_nonneg (cost_nn P d tn) (sq_nonneg _)) (mul_nonneg P.m_nonneg (sq_nonneg _))
  have step := lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right e cp)) hq
  have fl := lt_of_lt_of_le step (pow_le_pow_left₀ (by positivity) ug 2)
  linarith only [mul_lt_mul_of_pos_left fl p, cost, patch_nn F p l st q]

end
end CoulombR12.FlightDetails
