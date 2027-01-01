import CoulombR12.PrefixVolume.Theorem
import CoulombR12.PrefixVolume.Alternate

/-! The two admissible mass thresholds and the full or restricted D-star law in the same volume inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

/-- The variation following p:vol. Restricting the D-star time measure
to an arbitrary set includes the positive-time and the full variants.
There is a single A log N charge for the moved measurement. -/
theorem extra_measurement (supply : cal.Supply.{0} w.β) (p : Scales.Tiny w ε)
    (curv : Restore.Curvature B) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {Λ : Finset ℝ} {d : ℝ}, Dates.Slots w Λ d →
    ∀ᶠ M : ℝ in atTop, ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ β : ℝ, 0 < β → ∀ᶠ n : ℕ in atTop,
    ∀ {η : ℝ} {i : ℕ} {H : Full n} {q : Branch H} {m : Mode H} {δ : Bool}
      {o : Orientation q} {x : H.verts} {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
      {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {L : Shell q}
      {τ : State n → ℝ} {Ω : State n → Ed q → Measure ℝ} {R : Set (State n × Times q)}
      {W₀ : Set (Config (Ed q))} {f : State n × Times q → ℝ≥0∞} {g : Config (Ed q) → ℝ≥0∞},
    ∀ (j : Ed q) (U : Set ℝ), j.val ∈ q.order.forest.edgeSet → j.val ∉ q.order.R.edgeSet →
    label q j ∉ q.order.paths → Scales.maximum w ≤ η → η ≤ 1/18 → Measurable τ → MeasurableSet R → MeasurableSet W₀ →
    Measurable (R.domRestrict f) → Measurable (W₀.domRestrict g) → q.order.z x = x →
    Alternate w cal A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R W₀ f g j →
    payment B (induced A τ o j U Ω) R f ≤ ENNReal.ofReal (A.A*Real.log n) *
      (cap B ^ (H.edgeSet.ncard+1) * price w B Z k (b+1) *
      (ENNReal.ofReal (n:ℝ)⁻¹ ^ Fintype.card (Ed q) *
        bridgeCost w B A n η ^ TreeVolume.bridges q *
        ∫⁻ z in W₀, g z ∂((Measure.pi (laws w cal A η L F₀)).prod volume))) := by
  filter_upwards [geometry supply p curv tiny] with Z stage D dp du k b
  obtain ⟨a₀,ap,ext⟩ := stage D dp du k (b+1)
  refine ⟨a₀,ap,?_⟩
  intro Λ d sl
  filter_upwards [ext sl,eventually_ge_atTop 1] with M m hm A h low β bp
  filter_upwards [m A h low β bp,trace_ok w B A,flexible cal A h.tol sl h.fine hm]
    with n a tr flex η i H q m δ o x use u F₀ S₀ L τ Ω R W₀ f g j U keep np no
    lo hu mt mr mw mp mg root live
  rcases R.eq_empty_or_nonempty with e|e
  · simp [e,payment]
  obtain ⟨s,t⟩ := live.accept j keep np no a flex
  have p := s.one_more j U (t e)
  rw [trim,trim] at p
  exact p.trans (mul_le_mul_right (a.restricted lo hu sl tr mt mr mw mp mg root s) _)

end
end CoulombR12.PrefixVolume
