import CoulombR12.SpanDetails.Product
import CoulombR12.PaperPowers.Later

/-! Both final exponent margins follow from the hierarchy already chosen for the other tests, for every bridge count up to G. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open PaperPowers
open CoulombR3.Section3
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {w : Coordinates.Range} {b d η γ d₂ e a' : ℝ} {J₀ k : ℕ}

lemma small_numbers : 30*μ₀+μ₁ < 1/6 ∧ 35*μ₁ < μ₀/2 := by
  norm_num [μ₀,μ₁,Tree.d₀,Fan.η]

/-- Simultaneous exponent tests for the fixed manuscript parameters.
In particular, the factor 500 is unchanged. -/
theorem margin (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (a : a' < w.α) (u : d ≤ 2*w.p.lam) :
    8*w.α+charge w.g w.α+2*a'+10*τ+12*d*w.g < μ₁ ∧
      30*μ₀+μ₁ < 1/6 ∧ 35*μ₁ < μ₀/2 := by
  have b₁ : w.α ≤ charge w.g w.α := by
    unfold charge
    apply le_mul_of_one_le_left h.alpha.pos.le
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have z : 0 ≤ 100*(w.g:ℝ)*theta J₀ ψ := by unfold theta;positivity [h.marks.pos]
  refine ⟨?_,small_numbers⟩
  linarith only [b₁,z,a,(loss h t.le u).2.1,h.alpha.cycle,t.pos,room.1]

theorem paid (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (l : 0 ≤ a') (a : a' < w.α) (z : 0 ≤ d) (u : d ≤ 2*w.p.lam) (s : k ≤ w.g) :
    -1+8*w.α+charge w.g w.α-1/6+30*μ₀+2*a' < -1-10*τ-12*d*k ∧
    -1+8*w.α+charge w.g w.α+34*μ₁-μ₀/2 < -1-10*τ-12*d*k := by
  have ⟨g,p,q⟩ := margin h t a u
  have c : 12*d*k ≤ 12*d*w.g := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s) (by positivity)
  constructor <;> linarith only [l,g,p,q,c]

/-- The covered powers remain below the budget with the same choice of all
parameters and every positive sample size. -/
theorem target (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (l : 0 ≤ a') (a : a' < w.α) (z : 0 ≤ d) (u : d ≤ 2*w.p.lam) (s : k ≤ w.g)
    (n₁ : 1 ≤ (n:ℝ)) (m : μ₀/2 ≤ M) (qp : 0 < Q) :
    (n:ℝ)^(-2+24*μ₀+8*w.α+charge w.g w.α) * (n:ℝ)^((1/2:ℝ)+5*μ₀) *
      (n:ℝ)^((1/3:ℝ)+μ₀+2*a') ≤ (n:ℝ)^(-1-10*τ-12*d*k) ∧
    (n:ℝ)^(-2+24*μ₁+8*w.α+charge w.g w.α) * ((n:ℝ)^(-M)*Q^2) *
      (TwoIntegral.DM n M / ((n:ℝ)^(-(1/2:ℝ)-5*μ₁)*Q)^2) ≤ (n:ℝ)^(-1-10*τ-12*d*k) := by
  have ⟨p,q⟩ := paid h t l a z u s
  rw [low (zero_lt_one.trans_le n₁)]
  exact ⟨Real.rpow_le_rpow_of_exponent_le n₁ p.le,
    (heavy_paid n₁ m qp).trans (Real.rpow_le_rpow_of_exponent_le n₁ q.le)⟩

end
end CoulombR12.SpanDetails
