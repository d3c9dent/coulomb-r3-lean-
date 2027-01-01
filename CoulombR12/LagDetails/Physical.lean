import CoulombR12.LagDetails.Integral
import CoulombR12.CycleTimes.Theorem

/-! The highest-level proof on actual edge clocks and the clipped physical multiplier. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LagDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reduction.Blocks
open CycleTimes

theorem physical_peak (h : Span cal u p M P) (x : Choice B u p a b δ k f)
    (hi : i ∈ cyclic (above G (sums B u f P.t₁) (P.N^u.ζ))) :
    level G (sums B u f P.t₁) (P.N^u.ζ) i * duration (f i) ≤
      2*spread cal u*Real.log P.N^2 * P.N^(-(2*a)) := by
  have hn : 1 ≤ P.N := by linarith [h.setup.n₃]
  obtain ⟨off,_,iso⟩ := x.cyclic_edge h hi
  apply peak (h:=duration ∘ f) (Real.rpow_pos_of_pos P.hN _)
    (Real.rpow_le_rpow_of_exponent_le hn x.bp.le)
    (by positivity [spread_pos cal u]) (fun i => mono h.setup B u (f i))
    (x.small h) (x.single G) hi
  simp only [Function.comp_apply,clock,off,↓reduceIte]
  exact h.lower _ iso

theorem physical (h : Span cal u p M P) (x : Choice B u p a b δ k f) (R : ℕ)
    (hm : 1 ≤ M)
    (one : 2*spread cal u*Real.log P.N^2 * P.N^(-(2*a)) ≤ 1/4)
    (two : (2*M*(2*spread cal u*Real.log P.N^2)+1)*P.N^(-(2*a)) < 1/2) :
    Lags B u R k f := by
  have hn : 1 ≤ P.N := by linarith [h.setup.n₃]
  unfold Lags
  intro W Z G rank U
  have e : Lag.Estimate G W R k Z (Lag.multiplier B u f) :=
    integrate (Real.rpow_pos_of_pos P.hN _)
      (Real.rpow_le_rpow_of_exponent_le hn x.bp.le)
      (by positivity [spread_pos cal u]) (zero_le_one.trans hm) one two
      (fun i => mono h.setup B u (f i)) (x.small h) (x.single G) (x.caps h G) rank
      (fun i => (h.setup.total_pos B u (f i) ⟨h.setup.h0 ▸ P.ht,le_rfl⟩).le)
  refine ⟨fun _ hi => x.cyclic_edge h hi,e.count,?_⟩
  intro m s E sort J shortest
  refine (e.lag s E sort J shortest).trans_eq (congrArg (capFactor Z W (⊤ : G.Subgraph) * ·) ?_)
  exact Finset.prod_congr rfl fun i hi => x.multiplier_eq h hi (s i)


end
end CoulombR12.LagDetails
