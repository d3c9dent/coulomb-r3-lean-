import CoulombR12.Primitive.Accuracy
import CoulombR3.Section2.ReducePhysical

/-! On a stopped prefix the physical edge above either cutoff has a unique partner. The comparison uses exactly the weights of the stopping tests. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)

theorem outward (e : b.G.Adj v y) : b.edge v y ∨ b.edge y v := by
  rcases b.tree.dist_eq_dist_add_one_of_adj b.root e with t|t
  · have dp : 0 < b.G.dist b.root v := by omega
    exact .inr ⟨dp,(exists_unique_treeParent b.G b.tree b.root _ dp).unique
      (treeParent_spec b.G b.tree b.root _ dp) ⟨e,t.symm⟩⟩
  have dp : 0 < b.G.dist b.root y := by omega
  exact .inl ⟨dp,(exists_unique_treeParent b.G b.tree b.root _ dp).unique
    (treeParent_spec b.G b.tree b.root _ dp) ⟨e.symm,t.symm⟩⟩

lemma reverse (d : high l B T u₀ i j) : high l B T u₀ j i := by
  rw [high,bulkWeight_symm]; exact d

include h
lemma reads (ne : i ≠ j) :
    high l B T u₀ i j ↔ (n:ℝ)^l.threshold < Graph.values F.base u₀ (labels hn hc) s(i,j) := by
  have r : bulkWeight B T u₀.A i j = Graph.values F.base u₀ (labels hn hc) s(i,j) :=
    Graph.reads h.setup.toSetup (B:=F.base) h.first.mem.2 u₀ hn hc _ _ ne
  rw [high,h.setup.size,r]

lemma hard (ne : i ≠ j) (m : high l B T u₀ i j) :
    strongPin B T u₀ (labels hn hc s(i,j)) := by
  rw [strongPin,h.setup.size]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Real.rpow_le_rpow_of_exponent_le p l.hard).trans_lt ((reads h ne).mp m)

include delta term in
theorem partner (a : i ≠ j) (b : i ≠ k) (u : high l B T u₀ i j)
    (v : high l B T u₀ i k) : j = k := by
  by_contra e
  have r := Reduction.Blocks.shared hn hc a.symm b (by simp [a,Ne.symm e])
  have p := hard h a.symm (reverse u)
  have q := hard h b v
  have c : 1+r₁.p.deltaStar ≤ 7/10+7/10 := by
    have m := r₁.p.hlam_lt
    norm_num at m
    linarith [r₁.p.hdelta_lt]
  have y := ((h.endpoint delta term).2.2.pairs _ _ r).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith [h.setup.n₃]) c)
  rw [Real.rpow_add B.hN] at y
  have np := B.hN
  exact y.not_gt (mul_lt_mul p (le_of_lt q) (by positivity) (lt_trans (by positivity) p).le)

end
end CoulombR12.ForceTree
