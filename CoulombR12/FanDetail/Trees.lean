import CoulombR12.Fan.Theorem
import CoulombR12.Fan.Chords

/-! Deriving the two auxiliary tree products from (eq:largertree), also at time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FanDetail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

open Sync
variable {e₀ : LocalEdge P}

open CoulombR3.Section3.Stop (Decay)
variable {w₁ : Weights} {S : Threshold w₁ (Initial.law F.extended)}
    {w₀ : ℕ → Monitor.Targets} {J₀ : ℕ → Set PhasePoint}

set_option maxHeartbeats 1300000

/-- The original inequality on graph weights, counted by edges. -/
def bound (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) :=
  ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Stop.Trees (Graph.sums (Initial.background F) u (labels hn hc) P.t₁)
      (302*m₀) ((n:ℝ)^(2:ℝ))

theorem before_or_start (L : Initial.Launch F u₀ P)
    (h : Marks.prior (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ)
    (e : LocalEdge P) (tag : Marks.marked (Initial.background F) u₀.ψ e) :
    e.initialScale * Marks.weight e T u₀.Tbar u₀.A ≤ P.N^(100*u₀.ψ) := by
  have H := L.setup
  rcases eq_or_lt_of_le (Marks.trace H.h0 e).time with z|z
  · have q := L.own_small tag
    rw [z,(Marks.wt_cont H.h0 (Initial.background F).hT u₀.tp u₀.ap H.n₃ e).2] at q
    exact q.le
  have v : Marks.Before (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ :=
    ⟨H.h0,z,H.n₃,u₀.tp,u₀.ap,h⟩
  exact (v.marked_bound tag).1

theorem domination (L : Initial.Launch F u₀ P)
    (h : Marks.prior (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ)
    (f : Sym2 (Fin n) → LocalEdge P) :
    presentWeights F u₀ f ≤ Graph.sums (Initial.background F) u₀ f P.t₁ := by
  have H := L.setup
  have n : 1 ≤ P.N := L.lng.le
  intro j
  simp only [presentWeights,Graph.values,Graph.sums,Graph.total]
  split
  · rename_i tag
    unfold Graph.budget
    refine max_le ?_ ?_
    · have nn : 0 ≤ Graph.inflation (Initial.background F) u₀.ψ := by
        unfold Graph.inflation
        positivity [u₀.pp]
      exact (Real.one_le_rpow n nn).trans
        (le_div_self (by positivity) (H.pos _) (min_le_left ..))
    rw [le_div_iff₀ (H.pos _),mul_comm]
    refine (before_or_start L h (f j) tag).trans (Real.rpow_le_rpow_of_exponent_le n ?_)
    unfold Graph.inflation
    exact le_mul_of_one_le_left (by positivity [u₀.pp]) (by
      linarith [Nat.cast_nonneg (α:=ℝ)
        (count (Initial.background F).T (cell (Initial.background F).T (Initial.background F).L0))])
  exact (H.real_end _ _ _).symm.le.trans (Graph.retain ..)

theorem trees_of_bound (L : Initial.Launch F u₀ P)
    (h : Marks.prior (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ)
    (o : Strong.IsOrbit F.extended y₀ P.t₁ P) (b : bound F u₀ P) :
    Trees F u₀ P y₀ := by
  have H := L.setup
  have hn : 3 ≤ n := by exact_mod_cast H.n₃.trans_eq L.count
  have hc := o.2.2.2.2.2.2.1
  have g := b hn hc
  have m := domination L h (labels hn hc)
  have l : Graph.values (Initial.background F) u₀ (labels hn hc) ≤
      presentWeights F u₀ (labels hn hc) := by
    intro z
    unfold presentWeights
    dsimp only
    split
    · exact le_max_right ..
    exact le_rfl
  have t := Graph.mono_tree g (l:=presentWeights F u₀ (labels hn hc))
    (fun i => le_trans (by exact measureReal_nonneg) (l i)) m
  constructor
  · intro k a G φ f r
    exact Stop.tree_charge (Graph.mono_tree t (fun _ => measureReal_nonneg) l)
      (bulkWeight_symm P T u₀.A) (Graph.reads (B:=Initial.background F) H o.2.1 u₀ hn hc) G f a r
  intro k a G φ f r
  exact Stop.tree_charge t (symmetric F u₀ P y₀) (Fan.reads o H u₀ hn hc) G f a r

end
end CoulombR12.FanDetail
