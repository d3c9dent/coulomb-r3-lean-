import CoulombR12.VolumeDetails.Density
import CoulombR12.PrefixVolume.Charges

/-! Physical ratios on any subset and versions of the time densities on each edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VolumeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open PrefixVolume
open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Volume
open FixedCoordinates (Prepared Prefix Measurements)
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration B} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
set_option maxRecDepth 4096

variable {use : Set (Ed q)}
open TreeVolume (Config pack pack_measurable chargePins charged integrate density_pi measurable_tensor)
variable {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}
    {τ : State n → ℝ} {μ₀ : Ed q → Measure ℝ}
variable {Ω : State n → Ed q → Measure ℝ} {p : Ed q → State n × ℝ → ℝ≥0∞}
open TreeVolume (Ranges spanR infR boundsR embed_pair pre rate pre_cast rate_sub
  mark_of_ranges free bridge surcharge charge expense charges cell_near)
open Restoration (deleted_bill)
open Coordinates.Range (Given)
open CoulombR3.Section4.Marginal (trial)
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

include r₁

/-- A subset of the original tree, before any projection has been taken. -/
theorem ratios (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (ev : Actual B A w i M q Ω hn hc) (D₁ : Finset (Ed q)) :
    (∏ j ∈ D₁, Volume.ratio B A τ o Ω F₀ j (history P 0)) =
      ∏ j ∈ D₁ with ¬tagged F₀ q j,
        ENNReal.ofReal (Graph.total B A (edge H hn hc j.val) P.t₁ /
          Graph.realMass B A (edge H hn hc j.val) P.t₁) := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases t : tagged F₀ q j
  · simp [Volume.ratio,t]
  have tag := mt (r₁.tags hn hc j).mpr t
  rw [ite_eq_left t,r₁.ordinary_ratio atStop o ev j t,Graph.total,ite_eq_right tag]
  rfl

/-- The densities are fixed before choosing bridge representatives. -/
theorem densities (sl : Dates.Slots w Λ d) (mt : Measurable τ)
    (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (ev : Actual B A w i M q Ω hn hc) (sh : OnShell L F₀ hn hc) :
    ∃ p : Ed q → ℝ → ℝ≥0∞, ∀ j,
      Measurable (p j) ∧ Ω (history P 0) j = (clock q j).withDensity (p j) ∧
      ∀ t, p j t ≤ bill cal₀ A τ o Ω L F₀ j (history P 0,t) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨fin,le⟩ := r₁.dominates sl atStop o ev sh
  exact Classical.skolem.mp fun j => by
    let _ := fin j
    exact version (bill_meas p cal₀ A mt o Ω L F₀ _ j)
      (fun t => bill_fin cal₀ A τ o Ω L F₀ j (_,t)) (le j)

end
end CoulombR12.VolumeDetails
