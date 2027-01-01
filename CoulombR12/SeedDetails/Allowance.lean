import CoulombR12.SeedDetails.Bridges
import CoulombR12.Seeds.Margin

/-! The exterior allowance using the sharp bridge count with the cost hypothesis as printed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SeedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open TreeVolume (Ed Times bridges lost label)
open FirstEquality (omitted chords mem_chords mapped_edges)
open Specification (insideCost omitted_if chord_image outer_count)
variable {n : ℕ} {H : Full n} {w : Coordinates.Range} {a₀ : Specification.Route w H}

open CoulombR12.Tree (d₀)
variable {d α ζ τ : ℝ}

theorem allowance (a₀ : Specification.Route w H) (p : 0 ≤ d)
    (nonneg : 0 ≤ α+ζ) (cost : (α+ζ)*(w.g:ℝ) + 12*d*w.g < d₀/4) :
    (α+ζ)*Seeds.extra a₀ + 12*d*((bridges a₀.q:ℝ)-insideCost a₀.q a₀.J) -
        (if 0 < Seeds.extra a₀ then d₀/2 else 0) - 1 - 10*τ ≤ -1 - 10*τ := by
  split
  next pos =>
    have h := restored a₀
    have j : (Seeds.extra a₀:ℝ) ≤ w.g := by exact_mod_cast h.2.2.le
    have b : (bridges a₀.q:ℝ) - insideCost a₀.q a₀.J ≤ w.g := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast Nat.sub_le_iff_le_add.mp (h.1.trans (h.2.1.trans h.2.2.le))
    linarith only [cost,mul_le_mul_of_nonneg_left j nonneg,
      mul_le_mul_of_nonneg_left b (show 0 ≤ 12*d by positivity),Tree.pos]
  next zero =>
    have e := Nat.eq_zero_of_not_pos zero
    rw [a₀.balanced e,e,Nat.cast_zero]
    linarith

theorem net (a₀ : Specification.Route w H) (p : 0 ≤ d)
    (nonneg : 0 ≤ α+ζ) (cost : (α+ζ)*(w.g:ℝ) + 12*d*w.g < d₀/4) (ε τ : ℝ) :
    1 + ε + τ + (α+ζ)*Seeds.extra a₀ + 12*d*(bridges a₀.q:ℝ) -
        (if 0 < Seeds.extra a₀ then d₀/2 else 0) +
        (-1-10*τ-12*d*insideCost a₀.q a₀.J) ≤ -9*τ+ε := by
  linarith only [allowance (τ:=τ) a₀ p nonneg cost]

end
end CoulombR12.SeedDetails
