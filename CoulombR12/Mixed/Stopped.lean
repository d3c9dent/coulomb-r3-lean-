import CoulombR12.Mixed.Consequences

/-! The information needed from the U tests. A witness is a visit of
the specified independent flights. For a large neighbour the product
test is used instead. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {ψ H A D x y : ℝ} {p₀ : LocalTestParams}
variable {ℓ : ℝ} {touch : ℝ → Prop} {flag : Prop}

structure Stopped (F : History N s c C r) (ψ Q ℓ : ℝ) (touch : ℝ → Prop) : Prop where
  speed : F.Q = Q
  lag : F.lag = ℓ
  floor : N ^ (-(1/3:ℝ)) ≤ F.Q
  tail : F.D ≤ N^(-ψ/40)
  product : F.H * F.D ≤ N^(ψ/1000)
  visit : 1 < F.H → F.H * F.D ≤ N^(-4*(ψ/1000)) ∨ touch F.τ

structure Quiet (p : LocalTestParams) (N s : ℝ) (r : ℝ → ℝ) : Prop where
  reg : Regular s r
  small : s ≤ 1
  diffuse : ∀ v ≤ s, Diffuse N v (z p N) (Repeat.b N) r
  price : ∀ v ≤ s, splitScale N * mass N r (Icc 0 v) ≤ z p N

def Classified (p : LocalTestParams) (N s c C ψ Q ℓ : ℝ) (r : ℝ → ℝ)
    (touch : ℝ → Prop) (flag : Prop) :=
  (∃ F : History N s c C r, Stopped F ψ Q ℓ touch ∧ (N^(-p.chi) ≤ F.θ → flag)) ∨
    Quiet p N s r

structure Light (p : LocalTestParams) (N s : ℝ) (r : ℝ → ℝ) : Prop where
  reg : Regular s r
  small : ∀ v ≤ s, impulse N v r ≤ (z p N)^2 * N^(-(1/3:ℝ))
  price : ∀ v ≤ s, light p N * mass N r (Icc 0 v) ≤ z p N

namespace Stopped
variable {F : History N s c C r} {G : History N u c C q}
    (f : Stopped F ψ Q ℓ touch) (g : Stopped G ψ Q ℓ touch) (S : Scale p₀ A H ψ C N)
include f g S

theorem cross_or_visit :
    min (F.D*G.H) (G.D*F.H) ≤ (z p₀ N)^2 ∨ touch F.τ ∧ touch G.τ := by
  have x := S.secondary f.tail
  have y := S.secondary g.tail
  by_cases h : F.H ≤ 1
  · exact Or.inl (min_le_of_right_le ((mul_le_of_le_one_right G.dn h).trans y.2.1))
  by_cases j : G.H ≤ 1
  · exact Or.inl (min_le_of_left_le ((mul_le_of_le_one_right F.dn j).trans x.2.1))
  have n := mul_nonneg F.hn.le F.dn
  have n' := mul_nonneg G.hn.le G.dn
  rcases f.visit (lt_of_not_ge h) with a|t
  · exact Or.inl (Scale.min_of_product (sq_nonneg _)
      (le_trans (le_of_eq (by ring)) (S.product a g.product n n')))
  rcases g.visit (lt_of_not_ge j) with a|t'
  · exact Or.inl (Scale.min_of_product (sq_nonneg _)
      (le_trans (le_of_eq (by ring)) (S.product a f.product n' n)))
  exact Or.inr ⟨t,t'⟩

end Stopped

end Passages.Mixed
end
end CoulombR12
