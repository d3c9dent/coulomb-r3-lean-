import CoulombR12.Pruning.Capacity
import CoulombR12.Pruning.Peaks

/-! Pull back the actual cycles, trees, and boosted weights to the selected vertices. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
variable {η : ℝ}

def low (r : Coordinates.Range) (l : ℕ) (N : ℝ) (j : ℕ) := N^(-Scales.lo r l j)
def high (r : Coordinates.Range) (l : ℕ) (N : ℝ) (j : ℕ) := N^(Scales.hi r l j)

theorem profile (s : Tests r b k) (hl : l ≤ r.g) (h : Graph.Setup P)
    (tiny : r.p.nu < u.ψ/10^8) (tree : Stop.Trees (sums B u f P.t₁) k (P.N^(1+r.δ')))
    (cycles : Safe B r u f) (H : Full n) :
    Blocks.Profile H.coe (pairs B u r l f H) (sums B u f P.t₁ ∘ embedEdge H)
      ((Moments.clock B u ∘ f) ∘ embedEdge H) r.g P.N r.δ'
      (low r l P.N) (high r l P.N) (Scales.lo r l) (Scales.hi r l) := by
  have np : 1 ≤ P.N := by linarith [h.n₃]
  intro j hj
  have z := valid r hj
  have ap := (Scales.bounds r l j).1
  have bp := s.pos.trans_le (s.floor l hl j z).2
  obtain ⟨bu,bl⟩ := upper r l j
  refine ⟨bp,bu,rfl,Real.rpow_le_rpow_of_exponent_le np
    (by linarith : -Scales.lo r l j ≤ Scales.hi r l j),
    fun e he => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le np bl) (heavy h tiny l e he),?_⟩
  apply pull_scale (G:=⊤) (w:=sums B u f P.t₁) (q:=Moments.clock B u ∘ f) _ H
  exact ⟨fun J co ac sz => tree J co ac (sz.trans (fits s hl z).2),cycles l hl j z⟩

theorem small_rank {D : SimpleGraph (Fin n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin n))) (rk : stampedRank F H.1 < g) :
    graphNullity H.1.sub.coe < g := by
  have c : H.1.sub.coe.Connected := (show H.1.sub.Connected from H.2).coe
  apply lt_of_le_of_lt _ rk
  unfold graphNullity
  rw [card_connectedComponent_eq_one_iff.mpr c]
  unfold stampedRank edgeCount vertexCount
  rw [coe_edgeSet_ncard,Nat.card_coe_set_eq]; omega

end
end CoulombR12.Pruning
