import CoulombR12.RoughError.Trace

/-! A single level works for all stopped samples, lengths and thresholds at a given n. Its price is the original log-scale bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RoughError
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Primitive Returns
open scoped Interval
open Asymptotics
variable {N D G : ℝ}
set_option synthInstance.maxSize 8192

open Probe Exceptional SimpleGraph
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n : ℕ} {a T R C L s t K : ℝ} {F : FlowData a T}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ} {w₀ : Targets}
  {l : Primitive.Level} {M : ℝ}

def prefactor (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :=
  factor (bulkTraceConst F.base r₁.β) u₀.A

theorem one (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :
    1 ≤ prefactor F r₁ u₀ := leading (bulkTraceConst_pos F.base r₁.β).le

theorem admissible (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) :
    ∀ᶠ n : ℕ in atTop, ∃ l : Primitive.Level, l.threshold = reduced.threshold ∧
    price l n = prefactor F r₁ u₀ * Real.log n * principal n ∧
    ∀ {B : GroupSystem n} {w : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F r₁ u₀ D₀ Z Λ w hn hc x →
      Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
      r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n →
      Accurate l F r₁ u₀ B := by
  obtain ⟨J,D,p,q,k,z⟩ := proposition_bulk_proof.{0} F.base r₁.β r₁.γ
    r₁.hβ r₁.hβγ r₁.hγ r₁.C r₁.hC u₀.A u₀.ap r₁.c r₁.hc
  have loss : r₁.γ < 1/2-full.loss := by linarith [r₁.hγ,full.max]
  filter_upwards [eventually_ge_atTop k,Restoration.bulk_middle loss p,
    level (one F r₁ u₀)] with n h₀ m b
  obtain ⟨l,e,y⟩ := b
  refine ⟨l,e,y,?_⟩
  intro B w D₀ Z Λ hn hc x h start delta term
  have data := (h.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  obtain ⟨co,groups,rem,_⟩ := z _ h₀ (trial F.extended n) x.val B.t₁ B sys start.state
    start.sep start.probe data.tree data.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ r₁.β r₁.hβ co
  have hp : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,fun i => (a i).2.2,?_⟩
  · intro i t ht
    have u := m t (ht.2.trans (sys.2.1.trans F.base.hT_le_one))
    rw [Restoration.R,show -(1/2:ℝ)+(1/2-full.loss) = -full.loss by ring] at u
    exact (rem i _ (a i) t ht.1 ht.2).trans (u.trans (transfer (by linarith : 1 ≤ (n:ℝ))))
  intro i j ne k t ht
  apply (localPair_trace_of_bulk sys hn u₀.ap groups ne ht).2.trans
  rw [h.setup.size,e] at k
  rw [h.setup.size,y]
  exact trace hp (bulkTraceConst_pos F.base r₁.β) u₀.ap k

end
end CoulombR12.RoughError
