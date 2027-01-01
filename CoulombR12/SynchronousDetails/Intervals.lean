import CoulombR12.SynchronousDetails.Tests

/-! The actual graph quantile intervals for marked, isolated and recent edges, including the two directions of the central-span estimate. -/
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

open CoulombR3.Section1 CoulombR3.Section2
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {β M γ C : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}

def intervalOn (B : VlasovBackground) (u : Settings) (e : LocalEdge P) (l r : ℝ) :=
  Icc (clock B u e l) (clock B u e r)

theorem mark (tag : marked B u.ψ e) :
    diam (intervalOn B u e (1/4) (3/4)) = B.T/2 := by
  simp only [intervalOn, clock, ite_eq_left tag]
  rw [Real.diam_Icc (by linarith [B.hT])]
  ring

theorem unmarked (off : ¬marked B u.ψ e) (l r : ℝ) :
    intervalOn B u e l r = Dates.core B u e l r := by
  simp only [intervalOn,clock,ite_eq_right off,Dates.core]

theorem isolated (h : CycleTimes.Span cal u p M P)
    (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε) :
    duration e ≤ 2*spread cal u * Real.log P.N^2 * diam (intervalOn B u e (1/4) (3/4)) ∧
    (P.N^(-u.ψ/100) ≤ primary e →
      intervalOn B u e (1/10) (9/10) ⊆ Icc (centre e-M*duration e) (centre e+M*duration e)) := by
  have mo := CycleTimes.mono h.setup B u e
  constructor
  · rw [intervalOn, Real.diam_Icc (mo (by norm_num : (1:ℝ)/4 ≤ 3/4)), Moments.clock_width off]
    exact h.lower e iso
  · intro hi t ht
    rw [unmarked off] at ht
    have a : |t-centre e| ≤ M*duration e := h.centre e off iso hi ht
    rw [abs_le] at a
    constructor <;> linarith

theorem recent_edge (h : CycleTimes.Span cal u p M P) (off : ¬marked B u.ψ e)
    (iso : ¬Isolated B e u.ε) (big : P.N^(-p.a/2) < (e.dStar u.Tbar).real univ) :
    ∃ z ∈ Icc (-u.Tbar) B.T,
      (physical B u e).real {t | P.N^(-(3/100:ℝ)) < |t-z|} ≤ P.N^(-(1/1000:ℝ)) ∧
      intervalOn B u e (1/10) (9/10) ⊆ Icc (z-P.N^(-(3/100:ℝ))) (z+P.N^(-(3/100:ℝ))) := by
  rw [unmarked off]
  exact h.nearby e ⟨iso,big⟩

end
end CoulombR12.SynchronousDetails
