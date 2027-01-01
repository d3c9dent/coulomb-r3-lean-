import CoulombR12.PaperPowers.Later
import CoulombR12.ExactScales.Launch
import CoulombR12.Flight.Seed

/-! The printed loss l₀, the physical seed charge and both launch payments including all restored bridges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Filter Asymptotics
variable {n m : ℕ} {x τ C ψ v N r : ℝ}

open PaperPowers
open Scales (maximum)
variable {J₀ : ℕ} {b η ε γ d₂ e : ℝ} {w : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels

def initial (w : Coordinates.Range) := 604*Fan.α₀ + charge w.g w.α

theorem cost (w : Coordinates.Range) : Flight.cost w ≤ initial w := by
  have e : Monitor.α₀ = Fan.α₀ := by
    norm_num [Monitor.α₀,Fan.α₀,Fan.β₀,Fan.γ₀]
  unfold Flight.cost Flight.floors initial charge
  rw [e]
  have a := w.ha
  linarith only [show 0 ≤ ((w.g:ℝ)+1)^3*w.α by positivity]

theorem margin (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (u : m ≤ w.g) :
    initial w + 12*maximum w*m + 10*τ < 1/10^8 ∧ 0 < τ ∧ τ < 1/10^10 := by
  have l := (both_losses h t.le (Or.inl rfl)).1
  have p : 0 < maximum w := (Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1
  have k : (m:ℝ) ≤ w.g := by exact_mod_cast u
  have a := h.alpha.pos
  have g := h.marks.pos
  have v : 0 ≤ 500*((w.g:ℝ)+1)^3*w.α := by positivity
  have z : 0 ≤ 12*maximum w*w.g := by positivity
  have y : 0 ≤ 100*w.g*theta J₀ ψ := by unfold theta;positivity
  have r : Tree.μ₁ ≤ 1/10^12 := by norm_num [Tree.μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  have f : 604*Fan.α₀ ≤ 1/10^12 := by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀]
  unfold initial charge
  refine ⟨?_,t.pos,?_⟩
  · linarith only [t.pos,l,y,r,f,mul_le_mul_of_nonneg_left k (show 0 ≤ 12*maximum w by positivity)]
  linarith only [l,v,z,y,r]

theorem medium (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (u : m ≤ w.g) (nn : 1 ≤ N) (a : x ≤ 1-Monitor.h₀) :
    N^(-x+initial w) * (N^(-(499/1000:ℝ)*(1-x)))^(2.03:ℝ) ≤
      N^(-1-10*τ-12*maximum w*m) := by
  have l := (margin h t u).1
  rw [show (499/1000:ℝ) = 0.499 by norm_num,ExactScales.medium (zero_lt_one.trans_le nn)]
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold Monitor.h₀ at a
  linarith

theorem large (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    (u : m ≤ w.g) (nn : 1 ≤ N) :
    N^(-1+Monitor.h₀+initial w) * (N^(-(1/1000:ℝ)))^(2.03:ℝ) ≤
      N^(-1-10*τ-12*maximum w*m) := by
  have l := (margin h t u).1
  rw [show (1/1000:ℝ) = 0.001 by norm_num,ExactScales.large (zero_lt_one.trans_le nn)]
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold Monitor.h₀
  linarith

end
end CoulombR12.LaunchDetails
