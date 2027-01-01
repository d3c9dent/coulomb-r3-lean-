import CoulombR12.Graph.Law
import CoulombR3.Section3.StopPressure

/-! Comparing unlabelled physical trees and unordered disjoint arms
using total masses alone. No comparison of individual bins is used. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

open SimpleGraph CoulombR3.Section3 CoulombR3.Section3.FirstEquality Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {Z D₀ : ℝ}
    {f : Sym2 (Fin n) → LocalEdge P} {r : Coordinates.Range}


variable {l v : Sym2 (Fin n) → ℝ} {k : ℕ}

theorem mono_tree (h : Stop.Trees v k R) (nn : ∀ i, 0 ≤ l i) (m : l ≤ v) :
    Stop.Trees l k R :=
  fun D c a size => (Finset.prod_le_prod₀ (fun i _ => nn i) (fun i _ => m i)).trans (h D c a size)

theorem mono_arms (nn : ∀ i, 0 ≤ l i) (m : l ≤ v) (i : Fin n) (L : ℝ) :
    (∑ D ∈ armFamily29 ⊤ i L, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, l e) ≤
    ∑ D ∈ armFamily29 ⊤ i L, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, v e :=
  Finset.sum_le_sum fun _ _ => Finset.prod_le_prod₀ (fun j _ => nn j) (fun j _ => m j)

def values (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P) :=
  fun j => Marks.weight (f j) B.T u.Tbar u.A

theorem weight_eq (H : Setup P) (ht : P.t₁ ≤ B.T) (u : Settings) (e : LocalEdge P) :
    Marks.weight e B.T u.Tbar u.A = bulkWeight P B.T u.A e.left e.right :=
  P.pulseWeightMeasure_real_univ _ _ H.h0 e.property.2
    (Repeat.regular e H.h0 le_rfl).pos B.hT u.tp u.ap H.n₃ ht

theorem reads (H : Setup P) (ht : P.t₁ ≤ B.T) (u : Settings)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Stop.Reads (bulkWeight P B.T u.A) (values B u (labels hn hc)) := by
  intro i j d
  let e := labels hn hc s(i,j)
  change bulkWeight P B.T u.A i j = Marks.weight e B.T u.Tbar u.A
  rw [weight_eq H ht u]
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using d)) with ⟨l,r⟩|⟨l,r⟩
  · change e.left = i at l
    change e.right = j at r
    rw [l,r]
  change e.left = j at l
  change e.right = i at r
  rw [l,r,bulkWeight_symm]

theorem adjoining (H : Setup P) (ht : P.t₁ ≤ B.T) (u : Settings)
    (y : Stop.Reads (bulkWeight P B.T u.A) v)
    (z : Stop.Trees v k R) (l : 2 ≤ k) (e f : LocalEdge P) (p : e.Adj f) :
    Marks.weight e B.T u.Tbar u.A * Marks.weight f B.T u.Tbar u.A ≤ R := by
  rw [weight_eq H ht u e,weight_eq H ht u f]
  let b := bulkWeight P B.T u.A
  have sym : ∀ i j, b i j = b j i := bulkWeight_symm _ _ _
  have u₁ : e.left < e.right := e.property.1
  have u₂ : f.left < f.right := f.property.1
  have d : e.left = f.left → e.right ≠ f.right :=
    fun a q => p.1 (Subtype.ext (Prod.ext a q))
  change b e.left e.right * b f.left f.right ≤ R
  rcases p.2 with h|h|h|h
  · rw [sym e.left,h]
    exact Stop.two_edges y z l _ _ _ (by omega) (d h) (by omega)
  · rw [sym e.left,sym f.left,h]
    exact Stop.two_edges y z l _ _ _ (by omega) (by omega) (by omega)
  · rw [h]
    exact Stop.two_edges y z l _ _ _ (by omega) (by omega) (by omega)
  rw [sym f.left,h]
  exact Stop.two_edges y z l _ _ _ (by omega) (fun m => d m h) (by omega)

end Passages.Graph
end
end CoulombR12
