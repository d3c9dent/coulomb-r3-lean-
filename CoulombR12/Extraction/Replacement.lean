import CoulombR12.Extraction.Boxes

/-! Cost 40 per edge includes all old and new restrictions, the changes on a bounded list and narrow moves on every other redrawn coordinate. -/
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

def accepted (H : G.Subgraph) (T : ℝ) (hn : 3 ≤ N)
    (B : ℝ) (M : ℕ) (Q : Sym2 V → Set ℝ) : Set (Sym2 V → ℝ) :=
  {t | (∀ e ∈ H.edgeSet, t e ∈ Q e) ∧ Accurate H T hn t B M}

theorem accepted_meas (H : G.Subgraph) (ht : 0 < T) (hn : 3 ≤ N) (B : ℝ) (M : ℕ)
    (mq : ∀ e ∈ H.edgeSet, MeasurableSet (Q e)) :
    MeasurableSet (accepted H T hn B M Q) := by
  simpa only [Pins.admissible,accepted,Set.notMem_empty,not_false_eq_true,and_true] using
    (admissible_meas H ht hn B M (E:=fun _ => ∅) (fun _ => MeasurableSet.empty) mq)

structure Replacement (H : G.Subgraph) (μ ν : Sym2 V → Measure ℝ) (T N : ℝ) (M : ℕ)
    (E Q : Sym2 V → Set ℝ) : Prop where
  mass : ∀ e ∈ H.edgeSet, μ e univ = ν e univ
  valid : ∀ e ∈ H.edgeSet, Q e ⊆ Iic T
  data : ∃ D S : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ H.edgeSet ∧ S.card ≤ M ∧
    (∀ e ∈ H.edgeSet, e ∉ D → μ e = ν e ∧ (E e)ᶜ ⊆ Q e) ∧
    (∀ e ∈ D, (ν e).real univ ≤ 40 * (ν e).real (Q e)) ∧
    (∀ e ∈ D, e ∉ S → ∀ x ∉ E e, ∀ y ∈ Q e, |y-x| < blockLen T N)

theorem Replacement.pay (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    {P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop}
    (sz : ∀ X, P X → graphSizeD c B (Real.log N) X.1 ≤ 100)
    (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (p : Replacement H μ ν T N M E Q) :
    (timeProduct μ H).real (retained P (bins V T hn) E H) ≤
      40^H.edgeSet.ncard * (timeProduct ν H).real (accepted H T hn B M Q) := by
  obtain ⟨D,S,sub,card,stable,big,narrow⟩ := p.data
  apply swap_boxes D sub Q (fun e h x => (stable e h x).1) p.mass pos big
  intro X hX x hx y hy
  obtain ⟨g,eq⟩ := stampFibre_mem.mp hX
  have olde (e) (he : e ∈ H.edgeSet) : x e ∉ E e :=
    (stamp_of_box hx e (by rwa [eq])).2
  have newe (e) (he : e ∈ H.edgeSet) : mix D (x,y) e ∈ Q e := by
    by_cases h : e ∈ D
    · simpa [mix,h] using hy e h
    simpa [mix,h] using (stable e he h).2 (olde e he)
  refine ⟨newe,?_⟩
  rw [← eq]
  apply close_times ht hn hb hc hc' X (sz X g) hx _ card
  · intro e he hs
    by_cases m : e ∈ D
    · exact narrow e m hs _ (olde e (sub m)) _ (newe _ (sub m))
    simpa [mix,m] using blockLen_pos ht hn
  intro e he
  rw [eq] at he
  exact p.valid e he (newe e he)

end
end CoulombR12.Extraction
