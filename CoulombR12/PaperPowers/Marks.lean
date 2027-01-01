import CoulombR12.PaperPowers.Weights

/-! Marked, unmarked and first coordinate powers with J₀ fixed in advance. -/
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

/-- β_r = 100 ψ, Ω = 10 ψ, v₀ = ψ/2 and the product slack is ψ/1000. -/
def theta (J₀ : ℕ) (ψ : ℝ) := 100*((J₀:ℝ)+1)*(100*ψ)

theorem mark_values (B : VlasovBackground) (ψ N : ℝ) :
    Passages.Graph.inflation B ψ =
      theta (Passages.count B.T (Passages.cell B.T B.L0)) ψ ∧
    Passages.Marks.cutoff N ψ = N^(-(1/3:ℝ)+10*ψ) ∧ ψ/40 = (ψ/2)/20 :=
  ⟨rfl,rfl,by ring⟩

structure Mark (G J₀ : ℕ) (lam α ψ : ℝ) : Prop where
  pos : 0 < ψ
  fine : 10^8*((G:ℝ)+1)^2 * theta J₀ ψ <
    min α (min lam (min Fan.α₀ (min Fan.γ₀ μ₁)))
  cost : 100*G * theta J₀ ψ < μ₁/1000
  single : theta J₀ ψ + 12*(100*ψ) + 6*ψ < Initial.ud/100

theorem marks (w : Weight G lam) (a : Alpha K G R lam α) (J₀ : ℕ) :
    ∀ᶠ ψ : ℝ in 𝓝[>] 0, Mark G J₀ lam α ψ := by
  have m := lt_min a.pos (lt_min w.pos (lt_min Fan.α₀_pos (lt_min Fan.γ₀_pos room.1)))
  let c := 100*((J₀:ℝ)+1)*100
  filter_upwards [positive,linear m (10^8*((G:ℝ)+1)^2*c),
    linear (by positivity [room.1] : 0 < μ₁/1000) (100*G*c),
    linear (by positivity [room.1.trans_le room.2.2.1] : 0 < Initial.ud/100) (c+1206)]
      with x p s b u
  have e : theta J₀ x = c*x := by unfold theta c; ring
  refine ⟨p,?_,?_,?_⟩ <;> rw [e]
  · rwa [← mul_assoc]
  · rwa [← mul_assoc]
  linarith only [u]

structure First (J₀ : ℕ) (lam α ψ ν : ℝ) : Prop where
  pos : 0 < ν
  shell : ν < lam/1000000/100
  initial : ν < α/10^4
  mark : ν < (ψ/1000)/10^5
  cells : ((J₀:ℝ)+1)*ν ≤ 1
  short : ν < 2*lam
  decay : 20*ν < μ₁/1000

theorem first_levels (w : Weight G lam) (a : Alpha K G R lam α) (b : Mark G J₀ lam α ψ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, First J₀ lam α ψ ν := by
  filter_upwards [positive,below (by positivity [w.pos] : 0 < lam/1000000/100),
    below (by positivity [a.pos] : 0 < α/10^4),below (by positivity [b.pos] : 0 < (ψ/1000)/10^5),
    linear (show (0:ℝ) < 1 by norm_num) ((J₀:ℝ)+1),
    below (by positivity [w.pos] : 0 < 2*lam),linear (by positivity [room.1] : 0 < μ₁/1000) 20]
      with ν p s j m c y l
  exact ⟨p,s,j,m,c.le,y,l⟩

end
end CoulombR12.PaperPowers
