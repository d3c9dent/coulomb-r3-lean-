import CoulombR12.PaperPowers.Marks

/-! The same global rank cutoffs work when δ and ν₁ are chosen after ψ. -/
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

attribute [local semireducible] Coordinates.Range.g Coordinates.Range.R

/-- One choice of all parameters down to and including ν₁.
The two bookkeeping group exponents of w are immaterial here. -/
structure Earlier (w : Coordinates.Range) (J₀ : ℕ) (ψ e : ℝ) : Prop where
  delta : w.δ' = w.p.deltaStar
  star : w.p.lamStar = 100*w.p.lam
  zeta : w.ζ = 10*w.p.lam
  weight : Weight w.g w.p.lam
  alpha : Alpha w.K w.g w.R w.p.lam w.α
  marks : Mark w.g J₀ w.p.lam w.α ψ
  small : w.δ' < min w.p.a (min e (ψ/1000))/10^5
  level : First J₀ w.p.lam w.α ψ w.p.nu

theorem choose (hk : 10 ≤ K) (J₀ : ℕ) (ep : 0 < e) :
    ∃ ψ : ℝ, ∃ w : Coordinates.Range, w.K = K ∧ Earlier w J₀ ψ e := by
  let G := coarseRank hk (1/20)
  let R := lastRank hk (1/20)
  obtain ⟨lam,f⟩ := (weights G).exists
  obtain ⟨α,h⟩ := (alphas hk f R).exists
  obtain ⟨ψ,b⟩ := (marks f h J₀).exists
  have ap : 0 < lam/1000000 := by positivity [f.pos]
  obtain ⟨d,dp,du,dc,ds⟩ := (positive.and
    ((below (by norm_num : (0:ℝ) < 1/10)).and
    ((below (by positivity : 0 < lam/1000000/100)).and
      (below (by positivity [b.pos] : 0 < min (lam/1000000) (min e (ψ/1000))/10^5))))).exists
  let δ := d/2
  have p : 0 < δ := half_pos dp
  have l : δ < d := half_lt_self dp
  have ⟨g,r⟩ := stable hk p (l.trans du)
  obtain ⟨ν,c⟩ := (first_levels f h b).exists
  let test : LocalTestParams :=
    ⟨lam,100*lam,d,ν,f.pos,f.small,le_rfl,f.star,dp,dc,c.pos,c.shell⟩
  have z : 10*lam < 1/100 := by
    have a := f.small
    norm_num at a
    linarith only [a]
  let w : Coordinates.Range := {
    K := K, δ := δ, δ' := d, α := α, ζ := 10*lam
    β := 1/80, γ := 1/40, C := 1, c := 1, p := test, hk := hk
    hd := p,hd' := l,hu := du,ha := h.pos,hz := le_rfl,hu' := z
    hβ := by norm_num,hβγ := by norm_num,hγ := by norm_num,hC := one_pos,hc := one_pos
    hα := by change ν < _; linarith only [c.initial,h.pos]
    ar := by change α*(lastRank hk δ : ℝ) < 1;rw [r];exact h.rank }
  have gw : w.g = G := g
  have rw' : w.R = R := r
  refine ⟨ψ,w,rfl,rfl,rfl,rfl,?_,?_,?_,?_,c⟩
  · rw [gw];exact f
  · rw [gw,rw'];exact h
  · rw [gw];exact b
  rw [w.p.a_eq]
  exact ds

theorem Earlier.replace {w : Coordinates.Range} (h : Earlier w J₀ ψ e)
    {γ : ℝ} (a : 0 < γ) (b : γ < 1/20) :
    Earlier {w with β := γ/2,γ := γ,hβ := half_pos a,hβγ := half_lt_self a,hγ := b}
      J₀ ψ e :=
  ⟨h.delta,h.star,h.zeta,h.weight,h.alpha,h.marks,h.small,h.level⟩

end
end CoulombR12.PaperPowers
