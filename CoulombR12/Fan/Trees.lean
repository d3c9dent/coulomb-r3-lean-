import CoulombR12.Fan.Weights

/-! Both physical and present-edge forms of the extended tree bound, read from the same stopped test. -/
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

theorem tree_size (p : r₁.β ≤ β₀/4000) : 302*m₀ ≤ Stop.treeSize r₁ := by
  refine le_trans (b:=bulkK0 r₁.β) ?_ (le_trans (le_max_right ..) (le_max_right ..))
  suffices e : ((302*m₀:ℕ):ℝ) ≤ 4/r₁.β from by
    exact_mod_cast e.trans (Nat.le_ceil _)
  apply (le_div_iff₀ r₁.hβ).mpr
  refine (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)).trans ?_
  norm_num [β₀,γ₀,m₀]

lemma liftTrees {v : Sym2 (Fin n) → ℝ} (g : r₁.β ≤ β₀/4000)
    (q : Graph.Consequences r₁ (Initial.background F) u₀ D Z₀' hn (labels hn hc) P.t₁)
    (t : Stop.Reads w v) (a : ∀ i, 0 ≤ v i)
    (b : v ≤ Graph.sums (Initial.background F) u₀ (labels hn hc) P.t₁)
    (sym : ∀ i j, w i j = w j i) :
    ExtendedTree w sym ((n:ℝ)^(2:ℝ)) := by
  intro k l G φ f tr
  have old : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Stop.tree_charge (Graph.mono_tree q.tree a b) sym t G f
    (l.trans (Nat.add_le_add_right (tree_size g) _)) tr).trans
      (Real.rpow_le_rpow_of_exponent_le old (show 1+r₁.δ' ≤ (2:ℝ) by linarith [r₁.hu]))

structure Trees (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) (y : Sample n) : Prop where
  physical : ExtendedTree (bulkWeight P T u.A) (bulkWeight_symm P T u.A) ((n:ℝ)^(2:ℝ))
  present : ExtendedTree (effective F u P y) (symmetric F u P y) ((n:ℝ)^(2:ℝ))

theorem trees (g : r₁.β ≤ β₀/4000)
    (q : Graph.Consequences r₁ (Initial.background F) u₀ D Z₀' hn (labels hn hc) P.t₁)
    (o : Strong.IsOrbit F.extended y₀ P.t₁ P)
    (v : Marks.Before (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ) :
    Trees F u₀ P y₀ := by
  let H : Graph.Setup P := ⟨v.h0,v.three⟩
  refine ⟨liftTrees g q (Graph.reads (B:=Initial.background F) H o.2.1 u₀ hn hc)
    (fun _ => measureReal_nonneg) (fun _ => H.physical v _) _,
    liftTrees g q (reads o H u₀ hn hc) ?_ (compare v _) _⟩
  intro z
  simp only [presentWeights]
  split
  · exact le_trans zero_le_one (le_max_left ..)
  exact measureReal_nonneg

end
end CoulombR12.Fan
