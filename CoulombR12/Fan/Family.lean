import CoulombR12.Fan.Order

/-! From the three kinds of necessary edge condition to the cardinality statement of Proposition p:fan. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


structure Certificates (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ) (e : FanEndpointPair)
    (y : Sample n) (w : Fin n → Fin n → ℝ) (i j : Fin n) : Prop where
  valid : ∀ k, (k = 0 → i ≠ j) → admit F J R d n e k
  from_left : ∀ l, regular w l → present w i l → ¬tag F ψ y i l →
    y l ∈ leaf F.extended J e.time n (left e)
  from_right : ∀ l, regular w l → present w j l → ¬tag F ψ y j l →
    y l ∈ leaf F.extended J e.time n (right e)
  from_inner : ∀ l r, regular w l → regular w r → present w l r →
    (y l,y r) ∈ link F J e.time ψ n
  symm : ∀ a b, w a b = w b a

namespace Certificates
variable (h : Certificates F J R d ψ e y₀ w i j)
include h

lemma path_ok (r : W.nEdge = k+2) (b : Between w i j W)
    (u : usable F ψ y₀ w i j W) :
    (fun l : Fin (k+1) => y₀ (route W l.val)) ∈ path F J e.time ψ n (left e) (right e) k := by
  refine ⟨?_,?_,?_⟩
  · have g := inside r 0
    exact h.from_left _ (u.reg g) b.begin_edge ((u.untag g).1 b.begin_edge.1)
  · have g := inside r (Fin.last k)
    have v := (b.final_edge r).flip h.symm
    exact h.from_right _ (u.reg g) v ((u.untag g).2 v.1)
  · intro a
    exact h.from_inner _ _ (u.reg (inside r a.castSucc)) (u.reg (inside r a.succ))
      (b.internal_edge r a)

lemma passes (b : Between w i j W) (u : usable F ψ y₀ w i j W) :
    matchesTest F J R d ψ e y₀ W := by
  obtain ⟨k,r⟩ : ∃ k : ℕ, W.nEdge = k+2 := ⟨W.nEdge-2,by have := W.hn.1; omega⟩
  have a := h.valid k (fun v o => by have := b.proper o; omega)
  unfold matchesTest
  rw [show W.nEdge-1 = k+1 by omega,check,ite_eq_left a]
  exact h.path_ok r b u

theorem card (q : Initial.lone F ψ A y₀) (nt : 1 < (n:ℝ))
    (tree : ExtendedTree w hw ((n:ℝ)^(2:ℝ)))
    (l : limited F J R d ψ C e y₀)
    (a : disjoint walk) (b : ∀ l, Between w i j (walk l)) :
    m ≤ bound C := by
  by_contra! v
  obtain ⟨f,t⟩ := select q nt tree a b v
  exact l (walk ∘ f) (fun u v r => a _ _ (f.injective.ne r))
    (fun x => h.passes (b _) (t x))

end Certificates

end
end CoulombR12.Fan
