import CoulombR12.CycleTrim.Probe

/-! Integrate one vector of density bins, with a freely chosen measurable outer set of dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrim
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion
open Spread (Loop atom atom_m skim skim_m trim roundTrip Layout liftOut)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T C Q : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {K : Set PhasePoint} {c : Loop V}

open CycleDensity
variable {N R b d : ℝ} {U : Set (V → ℝ)}

def gross (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (K : Set PhasePoint) (U : Set (V → ℝ)) (b d : ℝ) (R C : ℝ) (z : I → Spread.PairBin N) :=
  ∫⁻ t, ∫⁻ y, row a T R C z (pack t y) *
    test h F H u v K U b d (pack t y) ∂(volume.prod volume)

lemma pay (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (m : MeasurableSet K) (g : MeasurableSet U) (b d R C : ℝ) (z : I → Spread.PairBin N) :
    gross h F H u v K U b d R C z =
      ∫⁻ τ, ∫⁻ P, row a T R C z (pull h F H u v τ P).1 *
        probe h F H u v K U b d (pull h F H u v τ P).1 (pull h F H u v τ P).2 := by
  let f (x : Config I × ℝ) := row a T R C z x.1 * probe h F H u v K U b d x.1 x.2
  have mf : Measurable f :=
    ((row_m z).comp measurable_fst).mul (probe_m h F H u v K U b d m g)
  refine Eq.trans ?_ (change h F H u v f mf)
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro y
  have j : Measurable (probe h F H u v K U b d (pack t y)) :=
    (probe_m h F H u v K U b d m g).comp (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul _ j).symm

def pos (C : ℝ) (z : I → Spread.PairBin N) (i : I) := posScale C (z i)
def vel (C : ℝ) (z : I → Spread.PairBin N) (i : I) := velScale C (z i)

lemma single (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (l : 2 ≤ D.dist u v) (m : MeasurableSet K) (g : MeasurableSet U)
    (z : I → Spread.PairBin N)
    (pp : ∀ i, 0 < h.extend u v (pos C z) b i)
    (qp : ∀ i, 0 < h.extend u v (vel C z) d i)
    (cap : ∀ i, h.extend u v (vel C z) d i ≤ Q)
    {G : Set ((roundTrip h.tree u v l).rim → ℝ)} (gm : MeasurableSet G)
    (sub : ∀ τ ∈ U, Allows a T R C z (liftOut (h.reindex u v) τ).1 →
      (∀ i, τ i ∈ Icc (-a) T) ∧ skim (roundTrip h.tree u v l).rim τ ∈ G) :
    let c := roundTrip h.tree u v l
    gross h F H u v K U b d R C z ≤
      CycleSum.bill c.circ K (CycleIntegral.orbits F (fun i : c.rim => H i))
        (skim c.rim (h.extend u v (pos C z) b)) (skim c.rim (h.extend u v (vel C z) d)) G *
      expense a T Q c.rem := by
  rw [pay h F H u v m g]
  refine distribute (roundTrip h.tree u v l) F H m pp qp cap gm _ ?_
  intro τ P ne
  have e := to_phase h F H u v K U b d (pos C z) (vel C z) τ P
  let y := pull h F H u v τ P
  let L := {x : Config I | Allows a T R C z (fun i => (x.1 i).1)}
  by_cases k : y.1 ∈ L
  · unfold row at ne ⊢
    rw [indicator_of_mem k] at ne ⊢
    by_cases d₀ : τ ∈ U
    · obtain ⟨d,j⟩ := sub τ d₀ k
      rw [indicator_of_mem d₀] at e
      exact ⟨d,j,e.le⟩
    rw [indicator_of_notMem d₀] at e
    exact (ne e).elim
  unfold row at ne
  rw [indicator_of_notMem k,zero_mul] at ne
  contradiction

end
end CoulombR12.CycleTrim
