import CoulombR12.PinIntegrals.Matching
import CoulombR12.PinIntegrals.Removed

/-! The lifted path omits all paired edges in both histories, and the pin distances can be summed inside the same integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PinIntegrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PinEstimates
open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

def Cycles (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (k : ℕ)
    (a : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (J J' : Pins.Request n) (τ : Pins.Times n) :=
  ∀ (L : Finset (Sym2 H.verts)) (i : Sym2 H.verts),
    Chord B u a H hn hc L i → Chord B u a H hn hc' L i → L.card ≤ k →
    synchronized H J.sync L i → synchronized H J'.sync L i →
    let path := L.erase i
    (∀ j ∈ path, ¬block B u r J.slot (edge H hn hc j) ∧
      ¬block B u r J'.slot (edge H hn hc' j)) ∧
    (∫ t in common P Q,
      (∑ j ∈ path, |t-max (τ (embedEdge H j)) 0|) * kernel hn hc hc' (embedEdge H i) t) ≤
      (n:ℝ)^(-3*a/2)

theorem cycle (h : Bounds cal u r l k M a b' H hn hc hc' J J' τ) :
    Cycles B u r k a H hn hc hc' J J' τ := by
  intro L i ch ch' count sx sy path
  obtain ⟨unmarked,moment⟩ := h.cycle L i ch ch' count sx sy
  refine ⟨?_,?_⟩
  · intro j hj
    have v := unmarked j (Finset.mem_of_mem_erase hj)
    exact ⟨fun p => v.1 p.1,fun p => v.2 p.1⟩
  · simp_rw [Finset.sum_mul]
    exact moment

end
end CoulombR12.PinIntegrals
