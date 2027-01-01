import CoulombR12.CutAverage.Total

/-! Charge the cut pin after a second pin. Its feasible values may depend on the first reading. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutMarginal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}
open Returns.Chart (Twin)
open AnchorMeasure (allows amount amount_meas roots integrate)
open Interior (size size_center)
open CutControl (ends Fits Large Aligned Allowed)
variable {τ : ℝ} {L : Volume.Shell a₀.q} {A : Graph.Settings} {cal : Calibration F.base}
    {ν : Ed a₀.q → Measure RoughPin} [∀ j, SigmaFinite (ν j)]
    {j₂ : Ed a₀.q} {E : Set (Ed a₀.q → RoughPin)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}
open CutAverage (row)
open FirstEquality (power)
variable {C : ℝ≥0∞} {test : (Ed a₀.q → RoughPin) → Prop}
    (cn : (internal a₀).card ≤ N)
    (big : 1 ≤ C) (total : ∀ j ∈ internal a₀, ν j univ ≤ C)

def Point (ν : Ed a₀.q → Measure RoughPin) (j : Ed a₀.q)
    (M : ℝ≥0∞) (test : (Ed a₀.q → RoughPin) → Prop) :=
  ∀ g (U : Set RoughPin), (∀ u ∈ U, test (update g j u)) → ν j U ≤ M

def Outer (ν : Ed a₀.q → Measure RoughPin) (j j₂ : Ed a₀.q)
    (M₁ : ℝ≥0∞) (test : (Ed a₀.q → RoughPin) → Prop) :=
  ∀ g (U : Set RoughPin), (∀ u ∈ U, ∃ p, test (update (update g j₂ u) j p)) → ν j₂ U ≤ M₁

omit [∀ j, SigmaFinite (ν j)] in
lemma subset (u : Set RoughPin) (t : ν j₂ u ≤ M₁) (different : j₂ ≠ j)
    (h : ∀ g, test g → g j₂ ∈ u) : Outer ν j j₂ M₁ test := by
  intro g E e
  refine (measure_mono ?_).trans t
  intro r m
  obtain ⟨p,y⟩ := e _ m
  simpa only [update_of_ne different,update_self] using h _ y

lemma joint (e : j₂ ≠ j) (point : Point ν j M test) (outer : Outer ν j j₂ M₁ test)
    (me : MeasurableSet E) (b : ∀ g ∈ E, test g) (g : Ed a₀.q → RoughPin) :
    lmarginal ν {j₂,j} (E.indicator (fun _ => 1)) g ≤ M*M₁ := by
  rw [SelectedPins.pair me e]
  have h : Measurable (SelectedPins.two g j₂ j) := by
    unfold SelectedPins.two
    have m : Measurable (fun p : RoughPin × RoughPin => update g j₂ p.1) :=
      measurable_update'.comp (measurable_const.prodMk measurable_fst)
    exact measurable_update'.comp (m.prodMk measurable_snd)
  let D := SelectedPins.two g j₂ j ⁻¹' E
  let f (u : RoughPin) := ν j (Prod.mk u ⁻¹' D)
  have d : MeasurableSet D := me.preimage h
  have mf : Measurable f := measurable_measure_prodMk_left d
  have mt : MeasurableSet {u | f u ≠ 0} := (mf (measurableSet_singleton _)).compl
  have s := outer g {u | f u ≠ 0} (by
    intro u y
    obtain ⟨p,t⟩ := nonempty_of_measure_ne_zero (show ν j (Prod.mk u ⁻¹' D) ≠ 0 from y)
    exact ⟨p,b _ t⟩)
  rw [Measure.prod_apply d]
  refine le_trans ?_ (mul_le_mul_right s M)
  rw [←lintegral_indicator_const mt]
  apply lintegral_mono
  intro u
  by_cases a : f u = 0
  · exact a.le.trans bot_le
  rw [indicator_of_mem (show u ∈ {u | f u ≠ 0} from a)]
  exact point (update g j₂ u) _ (fun _ m => b _ m)

end
end CoulombR12.CutMarginal
