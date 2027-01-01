import CoulombR12.InitialDetails.Kernel
import CoulombR3.Section3.StartEvents

/-! Integrate the actual leaves and then take a union over label injections of a fixed tree shape. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

def instanceSet (F : ExtendedBackground) (N A x : ℝ) (D : SimpleGraph V) (f : V ↪ I) :=
  {y : I → Pt | ∀ i j, D.Adj i j → N^x ≤ W F N A y s(f i,f j)}

lemma pattern (F : ExtendedBackground) (hn : 3 ≤ N) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : ℝ) (tr : D.IsTree) (f : V ↪ I) :
    iid F I (instanceSet F N A x D f) ≤
      ENNReal.ofReal (fee F A p * N^(-p*(1+x))) ^ D.edgeFinset.card := by
  let g := kernel F hn ha hp ht x
  refine (Kernel.event_le (g.product_meas f D.edgeFinset) ?_).trans
    (g.integrate f tr _ (Finset.Subset.refl _))
  intro y hy
  apply Finset.prod_eq_one
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have a : D.Adj i j := SimpleGraph.mem_edgeFinset.mp he
    exact alert_one (by linarith : 1 < N)
      (show high F N A x (y ∘ f) i j from ⟨a.ne,hy i j a⟩)

def occurs (F : ExtendedBackground) (n : ℕ) (A x : ℝ) (D : SimpleGraph V) :=
  {y : Fin n → Pt | ∃ f : V ↪ Fin n, y ∈ instanceSet F n A x D f}

lemma labeled (F : ExtendedBackground) (hn : 3 ≤ (n:ℝ)) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : ℝ) (tr : D.IsTree) :
    iid F (Fin n) (occurs F n A x D) ≤
      (n:ℝ≥0∞)^Fintype.card V * ENNReal.ofReal (fee F A p * (n:ℝ)^(-p*(1+x))) ^ D.edgeFinset.card := by
  have bound : Fintype.card (V ↪ Fin n) ≤ n^Fintype.card V := by
    have e : Injective (fun f : V ↪ Fin n => (f : V → Fin n)) :=
      fun f g h => Embedding.ext (congrFun h)
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ e
  unfold occurs
  refine (any_le _ (pattern F hn ha hp ht x tr)).trans ?_
  exact mul_le_mul_left (by exact_mod_cast bound) _

end
end CoulombR12.InitialDetails
