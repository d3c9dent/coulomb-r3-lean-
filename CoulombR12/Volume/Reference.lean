import CoulombR12.Volume.Shell

/-! The three sample-independent pin laws and the separate bridge surcharge. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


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
    {F : FlowData α σ} {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration F.base} {q : Branch H} {m : Mode H}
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
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

def clock (q : Branch H) (j : Ed q) : Measure ℝ :=
  if paired q j then Measure.dirac 0 else volume

instance clock_finite (q : Branch H) (j : Ed q) : SigmaFinite (clock q j) := by
  unfold clock
  split <;> infer_instance

def flat (B : VlasovBackground) (A : Graph.Settings) (N Q : ℝ) :=
  N^(Graph.inflation B A.ψ)/Q

def packed (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (N Q : ℝ) (y : RoughPin) :=
  if across (radius w cal Q) y.2 then ENNReal.ofReal (N * flat B A N Q) else 0

def ordinary (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (η : ℝ) (q : Branch H) (j : Ed q) :=
  if lost q j then bridgePin w B A n η else basicPin w B A n

def tariff (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) (y : RoughPin) :=
  if paired q j then packed w cal A n (L.speed j) y
  else if tagged F₀ q j then ENNReal.ofReal (separateFactor cal A n (L.height j)) *
    ordinary w B A η q j y else ordinary w B A η q j y

def laws (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) :=
  law (clock q) (tariff w cal A η L F₀)

lemma packed_meas (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (N Q : ℝ) :
    Measurable (packed w cal A N Q) := by
  unfold packed
  apply Measurable.ite _ measurable_const measurable_const
  unfold across
  exact (measurableSet_le measurable_snd.fst.norm measurable_const).inter
    (measurableSet_le measurable_snd.snd.norm measurable_const)

lemma tariff_meas (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) :
    Measurable (tariff w cal A η L F₀ j) := by
  have h : Measurable (ordinary w B A η q j) := by
    unfold ordinary
    split
    · exact TreeVolume.bridge_meas ..
    exact TreeVolume.free_meas ..
  unfold tariff
  by_cases p : paired q j
  · simpa only [p,↓reduceIte] using packed_meas w cal A n (L.speed j)
  by_cases t : tagged F₀ q j
  · simp only [p,t,↓reduceIte]
    exact measurable_const.mul h
  simpa only [p,t,↓reduceIte] using h

lemma tariff_fin (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) (y : RoughPin) :
    tariff w cal A η L F₀ j y ≠ ⊤ := by
  have h : ordinary w B A η q j y ≠ ⊤ := by
    unfold ordinary
    split
    · exact TreeVolume.bridge_fin _ _ _ _ _ y
    exact TreeVolume.free_fin _ _ _ _ _ _ y
  unfold tariff
  split
  · unfold packed
    split
    · exact ENNReal.ofReal_ne_top
    exact ENNReal.zero_ne_top
  split
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
  exact h

end
end CoulombR12.Volume
