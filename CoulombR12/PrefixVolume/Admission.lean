import CoulombR12.PrefixVolume.Payment

/-! The physical restriction and all related pin configurations, with no endpoint selected as a first stopping time. -/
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
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

/-- An admitting history for the prescribed tree times. The unreduced
time list may be different for each sample in this section. -/
structure Represents (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b i : ℕ) (q : Branch H)
    (m : Mode H) (δ : Bool) (o : Orientation q) (use : Set (Ed q))
    (u : Times q → H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (L : Shell q) (τ : State n → ℝ) (Ω : State n → Ed q → Measure ℝ)
    (y : State n) (v : Times q) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  initial : history P 0 = y
  stop : τ y = P.t₁
  input : Prefix w cal A Λ β ε D Z i H hn hc
  clear : ExteriorResponse.Untriggered w B A (labels hn hc)
  order : Ordering.Result w B A k i hn hc m q
  dates : ∃ t, project q t = v ∧ Measurements w cal A M d Z k b i hn hc q.order t (u v) F₀ S₀ δ
  fit : Fits o use v (scene q i v (u v) F₀ S₀)
  actual : Actual B A w i M q Ω hn hc
  shell : OnShell L F₀ hn hc

variable {W₀ : Set (Config (Ed q))}

/-- `R` is the restriction on the input. The Borel set `W₀` on the
right can be enlarged and need not be the exact projection. -/
structure Admitting (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z η : ℝ) (k b i : ℕ) (q : Branch H)
    (m : Mode H) (δ : Bool) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (u : Times q → H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (L : Shell q) (τ : State n → ℝ) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (W₀ : Set (Config (Ed q))) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) : Prop where
  live : ∀ y v, (y,v) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Represents w cal A Λ β d M ε D Z k b i q m δ o use u F₀ S₀ L τ Ω y v hn hc
  cover : ∀ {y v}, (y,v) ∈ R → ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
    Represents w cal A Λ β d M ε D Z k b i q m δ o use u F₀ S₀ L τ Ω y v hn hc →
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (boxScaleP0 n η) P z →
      pack v z ∈ W₀ ∧ weak B A q F₀ hn hc * f (y,v) ≤ g (pack v z)

theorem Admitting.accept (h : Admitting w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R W₀ f g)
    (a : Geometry w cal₀ A Λ β d M ε D Z k b n) :
    Accepted w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R (R.indicator f) (W₀.indicator g) := by
  intro y v hv
  obtain ⟨P,hn,hc,t⟩ := h.live y v hv
  obtain ⟨t₁,eq,b₁⟩ := t.dates
  have j : Prepared w cal₀ A Λ β d M ε D Z i H hn hc := ⟨t.input,a.read t.input.input.prior⟩
  refine ⟨P,hn,hc,t.initial,t.stop,⟨hn,hc,t₁,⟨j,t.clear⟩,t.order,eq,b₁.record j a.bound.data⟩,
    t.fit,t.actual,t.shell,?_⟩
  intro z he
  obtain ⟨hw,upper⟩ := h.cover hv t z he
  rw [indicator_of_mem hv,indicator_of_mem hw]
  exact upper

end
end CoulombR12.PrefixVolume
