import CoulombR12.SupportSums.Extensions
import CoulombR12.SupportSums.Group
import CoulombR3.Section2.DominantBoundary

/-! Both levels of the relative estimate, including the high-rank improvement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SupportSums
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {M c B N ε C : ℝ} {n j k : ℕ} {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ}
    {H : ExteriorStamp G m} {F : Finset (Sym2 V)}

variable (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hC : 0 ≤ C)
    (big : 200*B*C + C^2 ≤ ε*B^2)
    (hwl : ∀ e l, 0 ≤ wl e l) (pos : 0 < weightP M c B (Real.log N) w wl H)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hv : stampVariation H.1 ≤ 100*B)
    (hd : (n:ℝ) ≤ 2*c*Real.log N) (hk : edgeCount H.1 + n ≤ k)

include hc hb hn hC big hwl pos hs hv hd hk

/-- R12 (eq:relwords) in full generality. Neither the added support
nor a single stamp on it is required to be connected. -/
theorem relwords (allow : StampedSubgraph G (Fin m) → Prop) (S : Finset G.Subgraph)
    (good : ∀ D : StampedSubgraph G (Fin m), D.sub ∈ S → allow D → Added F w M C H n j D)
    {α : ℝ} {t : ℕ → ℝ} {R : ℕ} (he : 0 < ε) (ha : 0 < α)
    (hr : α*R < 1) (hj : j ≤ R)
    (budget : extensionWeight F (weightP M c B (Real.log N) w wl) k H j ≤
      cutoff29 N α ε t (stampedRank F H.1) j) :
    let E := extensionWeight F (weightP M c B (Real.log N) w wl) k H j
    let A := Real.exp (203*(n:ℝ)/c)
    ∑ D ∈ S, mass M w wl allow D ≤ A*N^ε*E ∧
      A*N^ε*E ≤ A*N^(2*ε-α*j) ∧
      (t (stampedRank F H.1+j) ≤ -60 → A*N^ε*E ≤ A*N^(ε-20)) := by
  intro E A
  refine ⟨?_,?_⟩
  · rw [regroup]
    apply extensions hc hb hn hC big hwl pos hs hv hd hk
    intro X hx
    exact (Finset.mem_filter.mp hx).2.elim (good X)
  have b := cutoff_le29 hn he ha hr t (stampedRank F H.1) j hj
  have np := zero_lt_one.trans hn
  have step (y : ℝ) (hy : E ≤ N^y) : A*N^ε*E ≤ A*N^(ε+y) := by
    rw [Real.rpow_add np,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (mul_nonneg (Real.exp_pos _).le (by positivity))
  constructor
  · rw [show 2*ε-α*j = ε+(ε-α*j) by ring]
    exact step _ (budget.trans b.1)
  · intro h
    exact step (-20) (budget.trans (b.2 h))

end
end CoulombR12.SupportSums
