import CoulombR12.Extraction.Replacement

/-! The change to new measures is allowed to depend on the entire underlying graph, independently of its stamps. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section3.Pins
open ProbabilityTheory
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {H : G.Subgraph} {μ ν : Sym2 V → Measure ℝ}
    [∀ e, IsFiniteMeasure (μ e)] [∀ e, IsFiniteMeasure (ν e)]
    {κ : Sym2 V → ℝ → Fin m} {E Q : Sym2 V → Set ℝ}
    {P : ConnStampedSubgraph G (Fin m) → Prop}
    {T N B c : ℝ} {M : ℕ}

def Replaced (μ : Sym2 V → Measure ℝ) (E : Sym2 V → Set ℝ)
    (T : ℝ) (hn : 3 ≤ N) (B : ℝ) (Z : ℝ) (M : ℝ)
    (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) (a : ℕ → ℝ)
    (P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop) : Prop :=
  ∀ (M₀ : ℕ) (w' : G.Subgraph → Sym2 V → Measure ℝ) [∀ H e, IsFiniteMeasure (w' H e)]
    (Q : G.Subgraph → Sym2 V → Set ℝ),
    (∀ H ∈ underlying P, Replacement H μ (w' H) T N M₀ E (Q H)) →
    Z/2 ≤ ∑ H ∈ underlying P, retainedCost F a M w H *
      (timeProduct (w' H) H).real (accepted H T hn B M₀ (Q H))

theorem replace_all {M : ℝ} (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (w : Sym2 V → ℝ)
    (me : ∀ e, MeasurableSet (E e)) (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop)
    (sz : ∀ X, P X → graphSizeD c B (Real.log N) X.1 ≤ 100) :
    let W := weightP (G:=G) M c B (Real.log N) w (binMass G μ (bins V T hn))
    let Z := selectionZ F A R a W
    let Good := fun X => P X ∧ 0 < W X
    1/2 ≤ (∑ X, if P X then selectionMass F A R a W X * assigned29 μ (bins V T hn) E X else 0) →
    Replaced μ E T hn B Z M w F a Good := by
  intro W Z Good low M₀ w' _ Q q
  apply (sum_unstamped (μ:=μ) (M:=M) (B:=B) (c:=c) (log_pos_of_three_le hn).le
    F A R a ha w (bins_meas ht hn) me P low).trans
  apply Finset.sum_le_sum
  intro H m
  have h : 0 ≤ outerWeight F a M w H :=
    mul_nonneg (ha _) (capFactor_pos M w H).le
  unfold retainedCost
  rw [mul_comm (40^_),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  exact (q H m).pay ht hn hb hc hc' (P:=Good) (fun X hx => sz X hx.1) pos

end
end CoulombR12.Extraction
