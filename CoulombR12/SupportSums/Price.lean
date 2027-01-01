import CoulombR3.Section3.DiagonalExtension

/-! Penalty comparison for arbitrary added supports, including disconnected supports. -/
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

/-- Conditions on the added stamped edges in (eq:relwords).
Only the union needs to be connected. -/
structure Added (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (M C : ℝ)
    (H : ExteriorStamp G m) (n j : ℕ) (D : StampedSubgraph G (Fin m)) : Prop where
  cover : ∀ v ∈ D.sub.verts, ∃ u, D.sub.Adj v u
  fresh : Disjoint H.1.sub.edgeSet D.sub.edgeSet
  size : D.sub.edgeSet.ncard = n
  connected : (graft H.1 D).IsConnected
  rank : stampedRank F (graft H.1 D) = stampedRank F H.1 + j
  cap : capFactor M w (H.1.sub ⊔ D.sub) = capFactor M w H.1.sub * capFactor M w D.sub
  variation : stampVariation (graft H.1 D) ≤ stampVariation H.1 + C

variable {D : StampedSubgraph G (Fin m)}

lemma Added.count (x : Added F w M C H n j D) :
    edgeCount (graft H.1 D) = edgeCount H.1 + n := by
  change (H.1.sub ⊔ D.sub).edgeSet.ncard = _
  rw [Subgraph.edgeSet_sup,Set.ncard_union_eq x.fresh,x.size]
  rfl

/-- The cost of a single admissible stamping, with its cap retained. -/
lemma Added.price (x : Added F w M C H n j D)
    (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hC : 0 ≤ C)
    (big : 200*B*C + C^2 ≤ ε*B^2)
    (hwl : ∀ e l, 0 ≤ wl e l) (pos : 0 < weightP M c B (Real.log N) w wl H)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hv : stampVariation H.1 ≤ 100*B)
    (hd : (n:ℝ) ≤ 2*c*Real.log N) :
    capFactor M w D.sub * edgeWeightProd wl D ≤ Real.exp (203*(n:ℝ)/c + ε*Real.log N) *
      (weightP M c B (Real.log N) w wl ⟨graft H.1 D,x.connected⟩ /
        weightP M c B (Real.log N) w wl H) := by
  have cost := exterior_penalty hc hb (Real.log_pos hn) hC big _ _ n x.count hs hd hv x.variation
  rw [← mul_div_assoc,le_div_iff₀ pos]
  unfold weightP
  dsimp only
  rw [graft_prod _ _ x.fresh,show (graft H.1 D).sub = H.1.sub ⊔ D.sub from rfl,x.cap]
  have p := Real.exp_le_exp.mpr (show -penaltyS c B (Real.log N) H.1 ≤
    203*(n:ℝ)/c + ε*Real.log N + -penaltyS c B (Real.log N) (graft H.1 D) by linarith)
  rw [Real.exp_add] at p
  have t := mul_le_mul_of_nonneg_right p (mul_nonneg
    (mul_nonneg (capFactor_pos M w H.1.sub).le (capFactor_pos M w D.sub).le)
    (mul_nonneg (edgeWeightProd_nonneg wl hwl H.1) (edgeWeightProd_nonneg wl hwl D)))
  convert t using 1 <;> ring

end
end CoulombR12.SupportSums
