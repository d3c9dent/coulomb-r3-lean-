import CoulombR12.PaperPowers.Later

/-! Simultaneous feasibility with no hierarchy presupposed. -/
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

attribute [local semireducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
/-- R12 Step 1 through the choices of β, γ, ε and d₂. The actual lists,
their extrema and every exponent in this statement belong to a single
choice of w. In particular the rank and fan constants do not use N.
This proposition audits the order printed in the paper independently
of the alternative power allocation in Exponents.rates. -/
theorem parameter_order (M₀ J₀ : ℕ) (ep : 0 < e) :
    ∃ (r : ℕ) (w : Coordinates.Range) (ψ b τ η ε d₂ : ℝ) (k : ℕ),
      Ranks.Enough r ∧ 10^4*(Ranks.limit r M₀:ℝ)/d₀ < w.K ∧
      4/(w.K:ℝ) < Fan.α₀/2 ∧ 2/Tree.initial ≤ w.K ∧
      w.β = w.γ/2 ∧ Earlier w J₀ ψ e ∧ Later w b τ η ε w.γ d₂ e ∧
      0 < b ∧ IsLeast ((fun y : ℕ × ℕ => hi w y.1 y.2) '' (Index w : Set (ℕ × ℕ))) b ∧
      IsGreatest ((fun y : ℕ × ℕ => Sync.size w.g (hi w y.1 y.2)) ''
        (Index w : Set (ℕ × ℕ))) k ∧ Floor w b ∧
      (∀ i ≤ w.g, ∀ j < w.J,
        2*10^7*((J₀:ℝ)+1)*((w.g:ℝ)+1)*(ε+levels w (i+1)) < lo w i j/1000) ∧
      ∀ d : ℝ, d = maximum w ∨ d = 2*w.p.lam →
        500*((w.g:ℝ)+1)^3*w.α + 12*d*w.g + 20*τ + 100*w.g*theta J₀ ψ < μ₁/100 ∧
        500*((w.g:ℝ)+1)^3*w.α + 12*d*w.g + 100*w.g*theta J₀ ψ < Fan.α₀/100 ∧
        theta J₀ ψ + 12*(100*ψ) + 20*d + 6*ψ < Initial.ud/10 := by
  obtain ⟨r,K,c,hk,l,g,t⟩ := cutoff M₀
  obtain ⟨ψ,w,rfl,h⟩ := choose hk J₀ ep
  obtain ⟨b,k,bp,bm,km,f⟩ := extrema w
  obtain ⟨τ,η,ε,γ,d₂,v⟩ := later w bp ep
  let w' : Coordinates.Range :=
    {w with β := γ/2,γ := γ,hβ := half_pos v.gp,hβγ := half_lt_self v.gp,hγ := v.bulk}
  have t' : Tiny w' ε := ⟨v.tiny.1,v.tiny.2.1,v.tiny.2.2⟩
  have a : Earlier w' J₀ ψ e := h.replace v.gp v.bulk
  have y : Later w' b τ η ε w'.γ d₂ e :=
    ⟨v.pos,v.bound,v.hp,v.small,t',v.ep,v.gp,v.gu,v.dp,v.du,v.goal,v.local_bound,v.bulk⟩
  refine ⟨r,w',ψ,b,τ,η,ε,d₂,k,c,l,g,t,rfl,a,y,bp,bm,km,?_,?_,?_⟩
  · intro i hi j hj
    exact f i hi j hj
  · intro i hi j hj
    exact ((coordinate a t' hi).2.2.2.2.2 j hj).2.2.2
  intro d hd
  exact both_losses a y.le hd

end
end CoulombR12.PaperPowers
