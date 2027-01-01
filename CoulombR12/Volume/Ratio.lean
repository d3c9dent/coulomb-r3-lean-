import CoulombR12.Volume.Reference

/-! Exactly the weak-edge ratio. Normalized time laws do not contribute an extra factor on omitted edges. -/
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
variable {y₀ : State n}

def physical (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (y : State n) (j : Ed q) :=
  volume.withDensity fun t => density B A.Tbar A.A τ (o.child j) (o.father j) (y,t)

def ratio (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ) (F₀ : Set (Sym2 (Fin n)))
    (j : Ed q) (y : State n) :=
  if tagged F₀ q j then (1 : ℝ≥0∞) else
    ENNReal.ofReal (max 1 ((Ω y j).real univ / (physical B A τ o y j).real univ))

def weakFactor (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ) (F₀ : Set (Sym2 (Fin n)))
    (y : State n) := ∏ j, ratio B A τ o Ω F₀ j y

def Actual (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range)
    (i : ℕ) (M : ℝ) (q : Branch H) (Ω : State n → Ed q → Measure ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ j : Ed q, Ω (history P 0) j = Dates.fresh B A w i M (edge H hn hc j.val)

lemma ratio_fin (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ) (F₀ : Set (Sym2 (Fin n)))
    (j : Ed q) (y : State n) : ratio B A τ o Ω F₀ j y ≠ ⊤ := by
  unfold ratio; split
  · exact ENNReal.one_ne_top
  exact ENNReal.ofReal_ne_top

lemma weak_lb (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ) (F₀ : Set (Sym2 (Fin n)))
    (y : State n) : 1 ≤ weakFactor B A τ o Ω F₀ y := by
  apply Finset.one_le_prod
  intro j _
  unfold ratio; split
  · exact le_rfl
  exact ENNReal.one_le_ofReal.mpr (le_max_left ..)

namespace Realizes
include r₁

lemma physical_eq (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    physical F.base A τ o (history P 0) j = Dates.physical F.base A (edge H hn hc j.val) := by
  rw [physical,physical_edge _ _ o j,time_measure r₁.physical_copy
    (r₁.ends.trans F.base.hT_le_one) F.base A.Tbar A.A atStop]

lemma ordinary_ratio (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (events : Actual F.base A w i M q Ω hn hc) (j : Ed q) (off : ¬tagged F₀ q j) :
    ratio F.base A τ o Ω F₀ j (history P 0) =
      ENNReal.ofReal (Graph.ratio F.base A (edge H hn hc j.val) P.t₁) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  have tag := mt (r₁.tags hn hc j).mpr off
  let e := edge H hn hc j.val
  have m := h.data.setup.prefix_pos F.base A e ⟨h.data.date.le,le_rfl⟩
  rw [h.data.setup.real_end] at m
  change 0 < (Dates.physical F.base A e).real univ at m
  rw [ratio,ite_eq_right off,events,r₁.physical_eq atStop o hn hc,Dates.fresh,
    ite_eq_right tag,Dates.Schedule.restricted h.data.toSchedule tag,
    mul_div_cancel_right₀ _ m.ne',max_eq_right (h.data.setup.ratio_lb _ _ _ ⟨h.data.date.le,le_rfl⟩)]

end Realizes

end
end CoulombR12.Volume
