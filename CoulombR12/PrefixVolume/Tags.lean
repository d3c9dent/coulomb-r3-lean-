import CoulombR12.PrefixVolume.Ranges

/-! The time at a block is zero. Every restored edge has small weight. -/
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

namespace Presented
include r₁

lemma member (j : Ed q) : label q j ∈ H.edgeSet :=
  embedded (edges_iff.mpr (edgeSet_mono r₁.span.2.1 j.property))

lemma tags (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    tagged F₀ q j ↔ Marks.marked B A.ψ (edge H hn hc j.val) := by
  obtain ⟨_,_,_,_,f⟩ := r₁.pay
  exact (f.dist _ (r₁.member j)).symm

lemma pairs (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    paired q j ↔ Extraction.block B A w i (edge H hn hc j.val) := by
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
    Extraction.Separate B A (Scales.levels w i) (edge H hn hc j.val) ∧
      d ≤ Scales.levels w i := by
  obtain ⟨_,_,_,y,r⟩ := r₁.pay
  obtain ⟨J,_,_,hi,_,req,_⟩ := r.time.dates
  have f := (r₁.tags hn hc j).mp tag
  have b := mt (r₁.pairs hn hc j).mpr out
  rw [← hi] at b ⊢
  exact ⟨y.data.apart sl.support (sl.all _ req.index) req.gap (r₁.member j) f b,
    (sl.sizes.d_lt (req.index.trans (Nat.le_succ _))).le⟩

end Presented

namespace Presented
include r₁

lemma small (o : Orientation q) (j : Ed q) (h : lost q j) :
    bulkWeight P B.T A.A (o.child j) (o.father j) ≤ P.N ^ Scales.maximum w := by
  let c := scene q i v t₀ F₀ S₀
  obtain ⟨leg,hn,hc,d₁,f⟩ := r₁.pay
  obtain ⟨_,a⟩ := f.gen.record.legal f.gen.sound i (putTimes q v) t₀ F₀ S₀
  have hr : Ordering.Result w B A k i hn hc m q := by
    obtain ⟨_,_,_,_,q,_⟩ := r₁
    exact q
  have p : 1 ≤ P.N := d₁.data.jump.one
  have t : q.tree.Adj (o.child j) (o.father j) := by
    have m := j.property; rwa [o.names] at m
  have no : ¬ c.forest.Adj (o.child j) (o.father j) := by
    unfold lost at h; rwa [o.names] at h
  have z := deleted_bill (c:=c) (j₁:=s(o.child j,o.father j)) (r₁.span.2.1 t) no
  refine (Restore.physical_price d₁.data hn hc (o.ne j)).trans ?_
  rcases Finset.mem_union.mp z with a₁|x
  · exact book_small (c:=c) p r₁.span.1 r₁.span.2.2.isAcyclic t a.outer a₁
  rcases Finset.mem_union.mp x with a₂|a₂
  · exact (off_mid (e:=s(o.child j,o.father j)) hr t (by simp at a₂; exact a₂)).elim
  exact book_small (c:=c) p r₁.span.1 r₁.span.2.2.isAcyclic t a.inner a₂

lemma bridge_floor (bound : Bounded w cal₀ A Λ d M ε D Z n)
    (p : TraceOK w B A n) (lo : Scales.maximum w ≤ η) (o : Orientation q) (j : Ed q)
    (h : lost q j) {s : ℝ} (u : s ≤ P.t₁) :
    (n:ℝ)^(-(1/2:ℝ)-η) ≤ P.r (o.child j) (o.father j) (pin s) := by
  have r := r₁.range bound o j s u
  have a : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  have ph := r₁.physical_copy
  rw [←ph.size]
  refine (Real.rpow_le_rpow_of_exponent_le a (show - (1/2:ℝ) - η ≤
    - (1/2:ℝ) - Scales.maximum w by linarith)).trans ?_
  exact TreeVolume.distance a (lt_of_lt_of_le
    (div_pos (boundsR _ _).2 P.hN) r.phase.1) (mul_pos (bulkTraceConst_pos ..) A.ap).le
      r.trace (by rw [ph.size]; exact p) (r₁.small o j h)

end Presented

end
end CoulombR12.PrefixVolume
