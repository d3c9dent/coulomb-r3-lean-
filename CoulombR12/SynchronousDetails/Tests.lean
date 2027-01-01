import CoulombR12.CycleTimes.Cyclic

/-! Arbitrary finite collections of the two cycle tests, expressed with the metric diameter. Exclusion of strict occurrences uses only left neighborhoods. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SynchronousDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync
set_option synthInstance.maxSize 8192

variable {V : Type} [Fintype V] {D : SimpleGraph V} {G : ℕ} {N t : ℝ}
    {q : ℝ → Sym2 V → ℝ → ℝ} {w : ℝ → Sym2 V → ℝ} {Λ : Finset (ℝ × ℝ)}
attribute [local irreducible] Sync.size

def witness (r : ℝ → ℝ → Prop) (D : SimpleGraph V) (G : ℕ) (N : ℝ)
    (Q : Sym2 V → ℝ → ℝ) (W : Sym2 V → ℝ) (a b : ℝ) :=
  let k := ⌈10^4*((G:ℝ)+1)^2/b⌉₊
  ∃ S : Finset (Sym2 V), loopSet D S ∧ ∃ h : S.Nonempty,
    r (N^(-2*a)) (diam (⋃ e ∈ S, interquartileInterval Q e) * S.inf' h W) ∧
    ((S.card ≤ k ∧ ∀ e ∈ S, r (N^b) (W e)) ∨
      ∃ H : D.Subgraph, H.Connected ∧ H.edgeSet.ncard ≤ k ∧ 2 ≤ graphNullity H.coe ∧
        (↑S : Set _) ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, r (N^(-a)) (W e))

def occurs (r : ℝ → ℝ → Prop) (D : SimpleGraph V) (G : ℕ) (N : ℝ)
    (Q : Sym2 V → ℝ → ℝ) (W : Sym2 V → ℝ) (Λ : Finset (ℝ × ℝ)) :=
  ∃ p ∈ Λ, witness r D G N Q W p.1 p.2

theorem iff_test (r : ℝ → ℝ → Prop) (D : SimpleGraph V) (G : ℕ) (N : ℝ)
    (Q : Sym2 V → ℝ → ℝ) (W : Sym2 V → ℝ) (a b : ℝ) (mono : ∀ e, Monotone (Q e)) :
    witness r D G N Q W a b ↔
      Test r D Q W (Sync.size G b) (N^(-a)) (N^b) (N^(-(2*a))) := by
  unfold witness Test Sync.size cycleMinWeight
  simp only [neg_mul]
  refine exists_congr fun S => and_congr_right fun _ => exists_congr fun h => ?_
  rw [CycleTimes.diameter Q mono S h]

theorem no_strict (mono : ∀ s e, Monotone (q s e))
    (cq : ∀ e p, Continuous fun s => q s e p) (cw : ∀ e, Continuous fun s => w s e)
    (ht : 0 < t) (old : ∀ s ∈ Ico 0 t, ¬ occurs (· ≤ ·) D G N (q s) (w s) Λ) :
    ¬ occurs (· < ·) D G N (q t) (w t) Λ := by
  rintro ⟨p,hp,h⟩
  apply first_safe cq cw ht _ ((iff_test _ _ _ _ _ _ _ _ (mono t)).mp h)
  intro s hs v
  exact old s hs ⟨p,hp,(iff_test _ _ _ _ _ _ _ _ (mono s)).mpr v⟩

end
end CoulombR12.SynchronousDetails
