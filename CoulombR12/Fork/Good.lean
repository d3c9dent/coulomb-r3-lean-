import CoulombR12.Fork.Charts
import CoulombR12.Fork.Cut
import CoulombR12.Fork.Fixed

/-! At fixed launch time the complement of the bad times pays the uniform cubic spatial bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

def remainder (P : Density T) :=
  let B := Window.canonical P
  let G := Real.exp (max 1 B.lip * (T - 0))
  B.remainder * (T - 0) * Real.exp (3 * max 1 B.lip * (T - 0)) * (G ^ 2 + G)

lemma remainder_nn (P : Density T) (tn : 0 ≤ T) : 0 ≤ remainder P := by
  have := (Window.canonical P).remainder_nonneg
  unfold remainder
  dsimp only
  positivity

theorem away_bound (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (pp : 0 < p) (dp : 0 < δ) (du : δ ≤ 1) (rn : 0 ≤ R)
    {S : Set R3} (u : ∀ v ∈ S, (a,v) ∈ ticket P X x R p r t y)
    (e : ∀ v ∈ S, (t,v) ∉ critical (cut P X x ha) (2*δ)) :
    volume S ≤ ENNReal.ofReal (price (remainder P) R * p^3 / δ^6) := by
  let k := cut P X x ha
  refine good_volume (f:=fun v => (k.parent v t).1) (w:=y) ?_
    (remainder_nn P (ht.1.trans ht.2)) dp du rn pp (fun v g => (u v g).2.2.1)
    (fun v g h => e v g ⟨ht,h⟩) ?_
  · intro v w
    obtain ⟨_,_,_,_,d,_⟩ := k.parent_variational v
    exact k.parent_taylor ht v w (d t ht).1.differentiableAt.hasFDerivAt
  · intro v g
    rw [show k.parent v t = _ from cut_eq P X x ha ht v]
    exact (u v g).2.2.2

end
end CoulombR12.Fork
