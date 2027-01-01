import CoulombR12.CutMarginal.Joint

/-! Integrate all remaining pin coordinates with their uniform ordinary mass bounds. -/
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

include cn big total in
lemma lift (I : Finset (Ed a₀.q)) (u : I ⊆ internal a₀)
    (h : ∀ (E : Set (Ed a₀.q → RoughPin)), MeasurableSet E →
      (∀ g ∈ E, test g) → ∀ g, lmarginal ν I (E.indicator (fun _ => 1)) g ≤ M) :
    allows ν (internal a₀) 0 (M*C^N) test := by
  intro E m k
  refine (Restriction.const_margin u (measurable_const.indicator m)
    (p:=0) (fun g _ => h E m k g)).trans (mul_le_mul_right ?_ _)
  refine le_trans ?_ (pow_le_pow_right₀ big
    ((Finset.card_le_card (Finset.sdiff_subset (s:=internal a₀) (t:=I))).trans cn))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun j e => total j (Finset.mem_sdiff.mp e).1

include cn big total in
lemma one (mj : j ∈ internal a₀) (p : Point ν j M test) :
    allows ν (internal a₀) 0 (M*C^N) test := by
  apply lift cn big total {j} (Finset.singleton_subset_iff.mpr mj)
  intro E m k g
  rw [SelectedPins.one m]
  exact p g _ (fun _ e => k _ e)

include cn big total in
theorem two (mj : j ∈ internal a₀) (ml : j₂ ∈ internal a₀)
    (ne : j₂ ≠ j) (p : Point ν j M test) (u : Outer ν j j₂ M₁ test) :
    allows ν (internal a₀) 0 (M*M₁*C^N) test :=
  lift cn big total {j₂,j} (Finset.insert_subset ml (Finset.singleton_subset_iff.mpr mj)) (fun _ => joint ne p u)

end
end CoulombR12.CutMarginal
