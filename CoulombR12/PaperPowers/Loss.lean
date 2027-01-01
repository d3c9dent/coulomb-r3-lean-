import CoulombR12.PaperPowers.Choice

/-! Fixed δ_A, both bridge exponents, the interval budget and the per-mark inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PaperPowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section4.Rates (below linear coarseRank lastRank positive)
open CoulombR12.Tree (d₀ μ₀ μ₁ ι₀)
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {K G R J₀ i j : ℕ} {δ δ' lam α ψ ε τ ν e : ℝ}

open Scales (levels hi lo maximum Tiny Floor)
variable {w : Coordinates.Range} {d b η γ d₂ : ℝ}

theorem costsmall (h : Earlier w J₀ ψ e) :
    w.g*(w.ζ + 24*w.p.lam + w.α) < d₀/100 ∧ 4*w.α < Fan.α₀ ∧
    w.p.deltaStar < w.p.a/100 ∧ 0 < w.δ ∧ w.δ < w.p.deltaStar := by
  refine ⟨?_,h.alpha.tiny,?_,w.hd,h.delta ▸ w.hd'⟩
  · rw [h.zeta]
    linarith only [h.weight.count,h.alpha.count]
  rw [w.p.a_eq]
  exact w.p.hdelta_lt

theorem fine (h : Earlier w J₀ ψ e) :
    10^8*((w.g:ℝ)+1)^2*theta J₀ ψ < min w.α (min w.p.lam (min Fan.α₀ (min Fan.γ₀ μ₁))) ∧
    w.p.deltaStar < ψ/1000/10^5 ∧ w.p.nu < ψ/1000/10^5 ∧
    0 < w.δ ∧ w.δ < w.p.deltaStar ∧
    w.p.deltaStar < min w.p.a (min e (ψ/1000))/10^5 ∧
    100*w.g*maximum w < w.p.nu := by
  have a := (Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1
  change 0 < maximum w at a
  refine ⟨h.marks.fine,?_,h.level.mark,w.hd,h.delta ▸ w.hd',h.delta ▸ h.small,?_⟩
  · rw [← h.delta]
    exact h.small.trans_le (div_le_div_of_nonneg_right
      ((min_le_right ..).trans (min_le_right ..)) (by norm_num))
  linarith only [a,Scales.reserve w]

theorem loss (h : Earlier w J₀ ψ e) (t : τ ≤ w.p.nu) (a : d ≤ 2*w.p.lam) :
    charge w.g w.α < w.p.a/10^4 ∧
    charge w.g w.α + 12*d*w.g + 20*τ + 100*w.g*theta J₀ ψ < μ₁/100 ∧
    charge w.g w.α + 12*d*w.g + 100*w.g*theta J₀ ψ < Fan.α₀/100 ∧
    theta J₀ ψ + 12*(100*ψ) + 20*d + 6*ψ < Initial.ud/10 := by
  have c := h.weight.bridge
  have p := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) w.g)
  have q := room.1.trans_le room.2.2.1
  refine ⟨by rw [w.p.a_eq];exact h.alpha.cap,?_,?_,?_⟩
  · linarith only [room.1,h.alpha.cycle,c,p,t,h.level.decay,h.marks.cost]
  · linarith only [room.1,room.2.1,h.alpha.cycle,c,p,h.marks.cost]
  linarith only [q,a,h.weight.reserve,h.marks.single]

/-- Both prescribed values of d, with the additional launch and
interval inequalities, for the very same choice of the exponents. -/
theorem both_losses (h : Earlier w J₀ ψ e) (t : τ ≤ w.p.nu)
    (a : d = maximum w ∨ d = 2*w.p.lam) :
    500*((w.g:ℝ)+1)^3*w.α + 12*d*w.g + 20*τ + 100*w.g*theta J₀ ψ < μ₁/100 ∧
    500*((w.g:ℝ)+1)^3*w.α + 12*d*w.g + 100*w.g*theta J₀ ψ < Fan.α₀/100 ∧
    theta J₀ ψ + 12*(100*ψ) + 20*d + 6*ψ < Initial.ud/10 := by
  apply (loss h t (d := d) ?_).2
  rcases a with rfl|rfl
  · exact (Hierarchy.max_le w).trans h.level.short.le
  exact le_rfl

end
end CoulombR12.PaperPowers
