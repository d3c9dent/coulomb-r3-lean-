import CoulombR12.CycleTrim.Time
import CoulombR12.CycleDensity.Trunk

/-! A measurable integrated chord test and its exact value after the change of variables. -/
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

variable (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
  (K : Set PhasePoint) (U : Set (V → ℝ)) (b d : ℝ)

def path (h : Layout D I) (u v : V) := (treePath D h.tree u v).support.toFinset

def probe (y : Config I) (s : ℝ) :=
  if h.extend u v (fun i => (y.1 i).1) s ∈ U ∧ initial h F H y ∈ localized (path h u v) K
  then edge F H b d s (initial h F H y) u v else 0

def test (y : Config I) := ∫⁻ s, probe h F H u v K U b d y s

lemma probe_m (m : MeasurableSet K) (g : MeasurableSet U) :
    Measurable (uncurry (probe h F H u v K U b d)) := by
  have i : Measurable fun x : Config I × ℝ => initial h F H x.1 :=
    (initial_m h F H).comp measurable_fst
  have s (j : V) : Measurable fun x : Config I × ℝ =>
      CycleLocal.orbit F.toDensity (H j) x.2 (initial h F H x.1 j) :=
    (CycleLocal.orbit_m F.toDensity (H j)).comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp i))
  have e : Measurable fun x : Config I × ℝ => h.extend u v (fun j => (x.1.1 j).1) x.2 :=
    (h.extend_m u v).comp ((show Measurable (fun x : Config I × ℝ =>
      fun j : I => (x.1.1 j).1) by fun_prop).prodMk measurable_snd)
  exact Measurable.ite ((g.preimage e).inter ((localized_m _ m).preimage i))
    ((atom_m ..).comp ((s u).sub (s v))) measurable_const

lemma test_m (m : MeasurableSet K) (g : MeasurableSet U) :
    Measurable (test h F H u v K U b d) :=
  (probe_m h F H u v K U b d m g).lintegral_prod_right'

lemma to_phase (p q : I → ℝ) (τ : V → ℝ) (P : V → PhasePoint) :
    let x := pull h F H u v τ P
    (∏ i, atom 1 (p i) (q i) (x.1.1 i).2) * probe h F H u v K U b d x.1 x.2 =
      U.indicator (fun τ => restricted F H (Spread.stem h.tree u v) (path h u v) K
        (h.extend u v p b) (h.extend u v q d) τ P) τ := by
  let x := liftOut (h.reindex u v) τ
  change (∏ i, atom 1 (p i) (q i) ((readout h F H x.1 P).1 i)) *
    (if h.extend u v x.1 x.2 ∈ U ∧
        initial h F H (pack x.1 (readout h F H x.1 P)) ∈ localized (path h u v) K then
      edge F H b d x.2 (initial h F H (pack x.1 (readout h F H x.1 P))) u v else 0) = _
  have e : h.extend u v x.1 x.2 = τ := h.extend_eq u v τ
  rw [e,restore]
  by_cases l : τ ∈ U
  · rw [indicator_of_mem l,restricted]
    by_cases q : P ∈ localized (path h u v) K
    · rw [ite_eq_left (And.intro l q),indicator_of_mem q,full_product,e]
    rw [ite_eq_right (fun g => q g.2),indicator_of_notMem q,mul_zero]
  simp [l]

end
end CoulombR12.CycleTrim
