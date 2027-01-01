import CoulombR12.EncounterDetails.Orbit
import CoulombR12.ScatteredPair.Flights

/-! Both unforced flights emerge from the same physical measurement and the same two-sided Kepler orbit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EncounterDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Scattering
open KeplerVolume (state)
open scoped Interval RealInnerProductSpace
variable {t σ N Q A p r s H P : ℝ} {z : PhasePoint} {x v : R3}

open ScatteredPair (initial Wside)
variable {n : ℕ} {G : GroupSystem n}

theorem natural_pair (e : LocalEdge G) (σ : ℝ) (p : G.x e.left σ ≠ G.x e.right σ) :
    let y := initial e σ
    let z := motion G.N y σ
    let c := (1/2:ℝ) • (G.v e.left σ+G.v e.right σ)
    z σ = y ∧
    (∀ t, (z t).1 ≠ 0 ∧ HasDerivAt (fun u => (z u).1) (z t).2 t ∧
      HasDerivAt (fun u => (z u).2) ((2/G.N) • coulombK (z t).1) t) ∧
    ∀ k : Bool, Tendsto (fun t => (z t).2) (if k then atTop else atBot) (𝓝 (Wside e σ k)) ∧
      SignedFlight.first G e σ (Wside e σ k) = (G.x e.left σ,c+(1/2:ℝ) • Wside e σ k) ∧
      SignedFlight.second G e σ (Wside e σ k) = (G.x e.left σ,c-(1/2:ℝ) • Wside e σ k) := by
  have hp : (initial e σ).1 ≠ 0 := sub_ne_zero.mpr p
  obtain ⟨a,b,h,t⟩ := solution G.hN hp σ
  refine ⟨a,b,fun k => ⟨?_,ScatteredPair.split e σ (Wside e σ k)⟩⟩
  cases k
  · exact t
  exact h

end
end CoulombR12.EncounterDetails
