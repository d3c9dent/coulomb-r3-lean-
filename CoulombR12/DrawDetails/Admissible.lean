import CoulombR12.ChosenTimes.Theorem

/-! Explicit constants for the new stamps and all paths. The recent time is in the very same window that controls the tail and contains the central deciles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.DrawDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2 ChosenTimes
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

def cap (r : Coordinates.Range) (k b : ℕ) (Z : ℝ) :=
  100*Z+2*(((b+r.g*k+r.g:ℕ):ℝ)+100)

def C₁₀ (r : Coordinates.Range) (k b : ℕ) (Z : ℝ) := 4+cap r k b Z+200

theorem path (x : Requirements B u r f H J k b d M Z hn τ) :
    stampVariation (Pins.restamp H (Pins.bins (Fin n) B.T
      (by exact_mod_cast hn : 3 ≤ (n:ℝ))) τ) ≤ cap r k b Z ∧
    ∀ (l : ℕ) (v : ℕ → Fin n), InjOn v (Iic l) → (∀ i < l, H.Adj (v i) (v (i+1))) →
      (∑ i ∈ Finset.range (l-1),
        |max (τ s(v i,v (i+1))) 0 - max (τ s(v (i+1),v (i+2))) 0|) ≤ C₁₀ r k b Z * B.T :=
  ⟨x.variation,x.tracks⟩

theorem centre_bounds (x : Requirements B u r f H J k b d M Z hn τ)
    (he : e ∈ H.edgeSet) (out : ¬block B u r J.slot (f e))
    (iso : Isolated B (f e) u.ε) (hi : P.N^(-u.ψ/100) ≤ primary (f e))
    (big : P.N^(-(1/10:ℝ)) ≤ Graph.total B u (f e) P.t₁) :
    |τ e-centre (f e)| ≤ P.N^d * duration (f e) ∧
      (P.N^(7/10:ℝ) < Dates.mass B u (f e) ∨
       P.N^(-(Scales.params r J.slot).chi) ≤ angle (f e) →
        |τ e-centre (f e)| ≤ M * duration (f e)) :=
  let h := x.physical e he out
  ⟨h.usual ⟨iso,hi,big⟩,fun p => h.fixed ⟨iso,hi,big⟩ p⟩

theorem nearby_time (s : Dates.Schedule D u r.p d M P)
    (x : Requirements B u r f H J k b d M Z hn τ)
    (he : e ∈ H.edgeSet) (weak : ¬ Isolated B (f e) u.ε)
    (large : P.N^(-r.p.a/2) < ((f e).dStar u.Tbar).real univ) :
    let z := location B u (f e)
    let Δ := P.N^(-(3/100:ℝ))
    z ∈ Icc (-u.Tbar) B.T ∧
      (physical B u (f e)).real (Icc (z-Δ) (z+Δ))ᶜ ≤ P.N^(-(1/1000:ℝ)) ∧
      Dates.core B u (f e) (1/10) (9/10) ⊆ Icc (z-Δ) (z+Δ) ∧
      τ e ∈ Icc (z-Δ) (z+Δ) := by
  have h := s.close (f e) ⟨weak,large⟩
  have out : ¬block B u r J.slot (f e) := fun t => weak (s.marks _ t.1)
  exact ⟨h.date,h.bound,h.center,(x.physical e he out).recentTime ⟨weak,large⟩⟩

end
end CoulombR12.DrawDetails
