import CoulombR12.Volume.Edges

/-! Block and mark flags on a projected tree. The gap needed by the separate-mark law is inherited from the admission. -/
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

def paired (q : Branch H) (e : Ed q) := e.val ∈ q.order.R.edgeSet
def tagged (F₀ : Set (Sym2 (Fin n))) (q : Branch H) (e : Ed q) := label q e ∈ F₀

namespace Realizes
include r₁

lemma member (j : Ed q) : label q j ∈ H.edgeSet :=
  embedded (edges_iff.mpr (edgeSet_mono r₁.span.2.1 j.property))

lemma tags (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    tagged F₀ q j ↔ Marks.marked F.base A.ψ (edge H hn hc j.val) := by
  obtain ⟨_,_,_,_,f⟩ := r₁.pay
  exact (f.dist _ (r₁.member j)).symm

lemma pairs (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    paired q j ↔ Extraction.block F.base A w i (edge H hn hc j.val) := by
  obtain ⟨_,_,_,_,f⟩ := r₁.pay
  rw [paired,f.gen.pairs,Ordering.blk,Pruning.mem_pairs]
  exact and_iff_right (edgeSet_mono r₁.span.2.1 j.property)

lemma pair_tag (j : Ed q) (pair : paired q j) : tagged F₀ q j := by
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  exact (r₁.tags hn hc j).mpr ((r₁.pairs hn hc j).mp pair).1

lemma kept (j : Ed q) (pair : paired q j) : j.val ∈ q.order.forest.edgeSet :=
  edgeSet_mono r₁.pay.1.sub pair

lemma atom (j : Ed q) (pair : paired q j) : v j = 0 := by
  obtain ⟨_,hn,hc,_,f⟩ := r₁.pay
  obtain ⟨J,τ,_,hi,_,_,_,h,_,onF,_⟩ := f.time.dates
  have b := (r₁.pairs hn hc j).mp pair
  rw [← hi] at b
  have rel := onF j.val (r₁.kept j pair)
  have t := rel.resolve_right fun a => a.2.1 ((r₁.tags hn hc j).mp (r₁.pair_tag j pair))
  exact (put_eq v j).symm.trans (t.trans (Dates.anchor h (r₁.member j) b))

lemma separate (sl : Dates.Slots w Λ d) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (j : Ed q) (tag : tagged F₀ q j) (out : ¬paired q j) :
    Extraction.Separate F.base A (Scales.levels w i) (edge H hn hc j.val) ∧
      d ≤ Scales.levels w i := by
  obtain ⟨_,_,_,y,r⟩ := r₁.pay
  obtain ⟨J,_,_,hi,_,req,_⟩ := r.time.dates
  have f := (r₁.tags hn hc j).mp tag
  have b := mt (r₁.pairs hn hc j).mpr out
  rw [← hi] at b ⊢
  exact ⟨y.data.apart sl.support (sl.all _ req.index) req.gap (r₁.member j) f b,
    (sl.sizes.d_lt (req.index.trans (Nat.le_succ _))).le⟩

end Realizes

end
end CoulombR12.Volume
