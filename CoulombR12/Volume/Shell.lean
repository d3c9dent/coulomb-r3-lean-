import CoulombR12.Volume.Conditional

/-! Physical ranges at block anchors with no enlargement of the velocity exponent. -/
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

open TreeVolume (phaseDiff scale point)

/-- Lower endpoints for dyadic speeds and heights, used only for marked edges. -/
structure Shell (q : Branch H) where
  speed : Ed q → ℝ
  height : Ed q → ℝ
  pos : ∀ e, 0 < speed e
  hp : ∀ e, 0 < height e

variable {L : Shell q}

def OnShell (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ j, tagged F₀ q j →
    let e := edge H hn hc j.val
    e.initialScale ∈ Icc (L.speed j) (2*L.speed j) ∧
      (¬paired q j → primary e ∈ Icc (L.height j) (2*L.height j))

def radius (w : Coordinates.Range) (cal : Calibration B) (q₁ : ℝ) :=
  spanR B w.β * (cal.Cq * (2*q₁))

def across (X : ℝ) (z : PhasePoint) := ‖z.1‖ ≤ X ∧ ‖z.2‖ ≤ X

namespace Realizes
include r₁

lemma marked_bound (bound : Bounded F w cal₀ A Λ d M ε D Z n)
    (o : Orientation q) (sh : OnShell L F₀ hn hc)
    (j : Ed q) (tag : tagged F₀ q j) (ht : s ∈ Icc 0 P.t₁) :
    across (radius w cal₀ (L.speed j)) (phaseDiff P (o.child j) (o.father j) s) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  have g := mark_of_ranges h.data.setup.n₃ (bound h _ _ (o.ne j) _ ht)
  have a := h.data.cert _ (h.data.marks _ ((r₁.tags hn hc j).mp tag))
  have c := (scale_edge o j hn hc ht a).trans
    (mul_le_mul_of_nonneg_left (sh j tag).1.2 (zero_le_one.trans cal₀.cq))
  have t := mul_le_mul_of_nonneg_left c g.rpos.le
  exact ⟨g.rq.trans t,g.uq.trans t⟩

lemma block_bound (bound : Bounded F w cal₀ A Λ d M ε D Z n)
    (sh : OnShell L F₀ hn hc)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P z₂)
    (j : Ed q) (pair : paired q j) :
    across (radius w cal₀ (L.speed j)) (z₂.1 j) := by
  let c := scene q i v t₀ F₀ S₀
  have t := r₁.pair_tag j pair
  rw [rel.kept j (r₁.kept j pair),datum]
  split
  · exact r₁.marked_bound bound o sh j t
      (show c.L.anchor (o.child j) ∈ Icc 0 P.t₁ from ⟨le_max_right ..,r₁.fits _⟩)
  rw [truth,r₁.atom j pair,Restoration.segment,TreeVolume.cast_zero _ le_rfl]
  exact r₁.marked_bound bound o sh j t
    (show pin 0 ∈ Icc 0 P.t₁ from ⟨le_max_right ..,max_le r₁.physical_copy.nn r₁.physical_copy.nn⟩)

end Realizes

end
end CoulombR12.Volume
