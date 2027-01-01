import CoulombR12.PaperPowers.Lists

/-! Quantifiers of eq:morepowers and the independent final choices of the last exponents. -/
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

/-- All remaining parameters are chosen after taking the minimum
over the coordinate lists. No relation to the future size of N is used. -/
structure Later (w : Coordinates.Range) (b τ η ε γ d₂ e : ℝ) : Prop where
  pos : 0 < τ
  bound : τ < 10^(-5:ℤ) * min b (levels w (w.g+1))
  hp : 0 < η
  small : η < τ/100
  tiny : Tiny w ε
  ep : ε < η/100
  gp : 0 < γ
  gu : γ < η/100
  dp : 0 < d₂
  du : d₂ < η/100
  goal : 4*γ < e
  local_bound : γ < w.p.a/100
  bulk : γ < 1/20

theorem later (w : Coordinates.Range) (bp : 0 < b) (ep : 0 < e) :
    ∃ τ η ε γ d₂ : ℝ, Later w b τ η ε γ d₂ e := by
  have h := lt_min bp (Scales.pos w (w.g+1))
  obtain ⟨τ,tp,ts⟩ := (positive.and (below (by positivity :
    0 < 10^(-5:ℤ)*min b (levels w (w.g+1))))).exists
  obtain ⟨η,hp,hu⟩ := (positive.and (below (by positivity : 0 < τ/100))).exists
  obtain ⟨ε,t,s⟩ := ((Scales.small w).and (below (by positivity : 0 < η/100))).exists
  obtain ⟨γ,g,u,l,m,r⟩ := (positive.and
    ((below (by positivity : 0 < η/100)).and ((linear ep 4).and
    ((below (by positivity [w.p.a_pos] : 0 < w.p.a/100)).and
      (below (by norm_num : (0:ℝ)<1/20)))))).exists
  obtain ⟨d₂,d,v⟩ := (positive.and (below (by positivity : 0 < η/100))).exists
  exact ⟨τ,η,ε,γ,d₂,tp,ts,hp,hu,t,s,g,u,d,v,l,m,r⟩

theorem Later.le (t : Later w b τ η ε γ d₂ e) : τ ≤ w.p.nu := by
  have h := t.bound
  norm_num at h
  linarith only [h,min_le_right b (levels w (w.g+1)),Scales.at_most w (w.g+1),t.pos]

theorem morepowers (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e) :
    10^6*((w.g:ℝ)+1)^2*max w.ζ w.p.lamStar < min μ₁ Fan.α₀ ∧
    10^8*((w.g:ℝ)+1)^4*w.α < w.p.a ∧ w.p.nu < w.α/10^4 ∧
    (∀ i ≤ w.g, ∀ j < w.J, lo w i j * Sync.size w.g (hi w i j) ≤ w.α) ∧
    0 < τ ∧ τ < 10^(-5:ℤ)*min b (levels w (w.g+1)) ∧
    0 < η ∧ η < τ/100 ∧ ε < η/100 ∧ γ < η/100 ∧ d₂ < η/100 := by
  refine ⟨?_,?_,h.level.initial,?_,t.pos,t.bound,t.hp,t.small,t.ep,t.gu,t.du⟩
  · rw [h.zeta,h.star]
    exact h.weight.size
  · rw [w.p.a_eq]
    exact h.alpha.small
  intro i _ j _
  exact (Scales.bounds w i j).2.2.2.le.trans (min_le_left ..)

end
end CoulombR12.PaperPowers
