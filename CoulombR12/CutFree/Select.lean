import CoulombR12.CutFree.Collect

/-! Choose an admissible reading after seeing the exact trajectory and its pin data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutFree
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
variable {N i l m : ℕ} {p : Sym2 (Fin n)}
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
open FirstEquality (power_le power_plus power_zero)
open Returns.Chart (multiplier multiplier_pos)
open Marks (raw)
open CutControl (mass pad pad_big)
open CutAverage (price whole)
open CutMarginal (matchesAll Point Outer)
variable {Q p ξ ρ ω : ℝ} {U : Force σ}
open Returns (Weights Threshold)
open CutRate (pay rate)
open CutVisits (Bound Model)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)} {D : ℝ} {good : i < d₀.len}
open CutTest (Budget Plain Window event Extra)
open PeakTree (Index level)
open CutControl (scale widen gap₀)
open CutVisits (total)
open DoubleVisit (Twice base)
open CoulombR12.Tree (μ₀ μ₁)
open ChordReturn (scales)
variable {δ : ℝ} (bd : Budget F S w A n N D τ) (small : τ ≤ μ₁/1000)
    (dp : 0 ≤ δ) (du : δ ≤ 1-μ₁/3) (live : Plain a₀ N v)

def pick (b : Space a₀) (d₀ : Line a₀ N) (i : Fin d₀.len) :=
  b.2 ⟨edge d₀ i.val,CutPath.mem d₀ i.isLt⟩

def Admits (d₀ : Line a₀ N) (x : B) (b : Space a₀)
    (r : ℝ) (T : Fin d₀.len → Set B) :=
  ∀ q, ∀ i, Large (pick b d₀ i) r q → ∃ l, Large (pick b d₀ l) r q ∧ x ∈ T l

variable {T : Fin d₀.len → Set B}
    {h : B} (u : initial h = history P 0)
    (a₁ : DataAt F a₀ P 0 v (radius n δ) (record h))
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (path : RootMove.controls F 0 a₀ v (d₀.f 0).val (N+1) f)
    (enter : Twice P (vertex d₀ 0) (vertex d₀ d₀.len)
      (cell σ F.base.L0) (radius n δ))
    (adm : Admits d₀ h (record h) (radius n δ) T)

include bd small dp du u a₁ start path enter adm in
omit [MeasurableSpace B] [StandardBorelSpace B] in
theorem accept : record h ∈ tests F S d₀ f D τ δ T record initial := by
  let g := (Seeds.extend (internal a₀) (record h)).1
  have eq (j) (e : j ∈ internal a₀) : (record h).2 ⟨j,e⟩ = g j := by
    simp [g,Seeds.extend,updateFinset,e]
  have p := pos bd δ
  have t := size bd small dp du
  obtain ⟨l,lr,_,c,i,w,a⟩ := CutControl.scales p (CutControl.aligned a₁ eq) d₀
    bd.nn bd.tp t.1 t.2.2
  rw [← eq _ (CutPath.mem d₀ w)] at a
  obtain ⟨j,m,k⟩ := adm _ ⟨i,w⟩ a
  refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨j,?_⟩⟩
  exact CutTest.hit bd (window bd small dp du l) k u a₁ start
    (Or.inl ⟨rfl,rfl⟩) path enter (CutVisits.ceiling bd.nn.le p lr bd.big bd.wide c) m

end
end CoulombR12.CutFree
