import CoulombR12.PaperPowers.Constants

/-! Graph powers chosen after the ranks and before the marked-edge scale. -/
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

/-- The first freely chosen small power is λ. In the manuscript
λ* = 100 λ and ζ = 10 λ. The final two inequalities reserve the cost
of either choice of the bridge exponent. -/
structure Weight (G : ℕ) (lam : ℝ) : Prop where
  pos : 0 < lam
  small : lam < 10^(-8:ℤ)
  star : 100*lam < 10^(-5:ℤ)
  zeta : 10*lam < Tree.initial
  count : G*(10*lam + 24*lam) < d₀/200
  size : 10^6*((G:ℝ)+1)^2*max (10*lam) (100*lam) < min μ₁ Fan.α₀
  bridge : 12*(2*lam)*G < μ₁/1000
  reserve : 20*(2*lam) < Initial.ud/100

theorem weights (G : ℕ) : ∀ᶠ lam : ℝ in 𝓝[>] 0, Weight G lam := by
  have a : 0 < min μ₁ Fan.α₀ := lt_min room.1 Fan.α₀_pos
  have b := room.1.trans_le room.2.2.1
  filter_upwards [positive,below (by norm_num : (0:ℝ)<10^(-8:ℤ)),
    linear (by norm_num : (0:ℝ)<10^(-5:ℤ)) 100,linear room.2.2.2 10,
    linear (by positivity [Tree.pos] : 0 < d₀/200) ((G:ℝ)*34),
    linear a (10^6*((G:ℝ)+1)^2*100),
    linear (by positivity [room.1] : 0 < μ₁/1000) (24*(G:ℝ)),
    linear (by positivity : 0 < Initial.ud/100) 40] with x p l z e c m d u
  refine ⟨p,l,z,e,?_,?_,?_,?_⟩
  · linarith only [c]
  · rw [max_eq_right (by linarith only [p] : 10*x ≤ 100*x)]
    linarith only [m]
  · linarith only [d]
  linarith only [u]

def charge (G : ℕ) (α : ℝ) := 500*((G:ℝ)+1)^3*α

/-- The negative weight allowance δ_A is kept at the manuscript
coefficient 500, without rounding it down in any of the loss bounds. -/
structure Alpha (K G R : ℕ) (lam α : ℝ) : Prop where
  pos : 0 < α
  rank : α*R < 1
  gap : ∀ δ : ℝ, 0 < δ → ∀ j < R,
    α < rankThreshold K δ j - rankThreshold K δ (j+1)
  tiny : 4*α < Fan.α₀
  count : G*α < d₀/200
  small : 10^8*((G:ℝ)+1)^4*α < lam/1000000
  cap : charge G α < lam/1000000/10^4
  cycle : charge G α < μ₁/1000

theorem alphas (hk : 10 ≤ K) (w : Weight G lam) (R : ℕ) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, Alpha K G R lam α := by
  filter_upwards [positive,linear (by norm_num : (0:ℝ)<1) (R:ℝ),gaps hk R,
    linear Fan.α₀_pos 4,linear (by positivity [Tree.pos] : 0 < d₀/200) (G:ℝ),
    linear (by positivity [w.pos] : 0 < lam/1000000) (10^8*((G:ℝ)+1)^4),
    linear (by positivity [w.pos] : 0 < lam/1000000/10^4) (500*((G:ℝ)+1)^3),
    linear (by positivity [room.1] : 0 < μ₁/1000) (500*((G:ℝ)+1)^3)]
      with α p r g t c a b u
  exact ⟨p,by rwa [mul_comm],g,t,c,a,b,u⟩

end
end CoulombR12.PaperPowers
