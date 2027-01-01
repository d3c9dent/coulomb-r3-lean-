import CoulombR12.Volume.Lost
import CoulombR12.Volume.Range

/-! The true radius of a bridge has the trace lower bound even for a heavy extra deletion on a different edge. -/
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

lemma top_pos (w : Coordinates.Range) : 0 < Scales.maximum w :=
  (Restore.last_pos w 0).trans (Restore.last_lt w 0)

lemma radius_small (p : 1 ≤ N) (h : 0 ≤ η) (u : η ≤ 1/18) :
    N⁻¹ ≤ boxScaleP0 N η ∧ boxScaleP0 N η ≤ N^(-(1/3:ℝ)) := by
  have pn := zero_lt_one.trans_le p
  rw [boxScaleP0_eq_rpow pn,←Real.rpow_neg_one]
  exact ⟨Real.rpow_le_rpow_of_exponent_le p (by linarith),
    Real.rpow_le_rpow_of_exponent_le p (by linarith)⟩

def TraceOK (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (n : ℕ) :=
  bulkTraceConst B w.β * A.A * Real.log n ≤ (n:ℝ)^Scales.maximum w

lemma trace_ok (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :
    ∀ᶠ n in atTop, TraceOK w B A n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power
    (top_pos w) (mul_pos (bulkTraceConst_pos B w.β) A.ap))] with n h
  exact h.le

namespace Realizes
include r₁

lemma small (o : Orientation q) (j : Ed q) (h : lost q j) :
    bulkWeight P F.base.T A.A (o.child j) (o.father j) ≤ P.N ^ Scales.maximum w := by
  let c := scene q i v t₀ F₀ S₀
  obtain ⟨leg,hn,hc,d₁,f⟩ := r₁.pay
  obtain ⟨_,a⟩ := f.gen.record.legal f.gen.sound i (putTimes q v) t₀ F₀ S₀
  have hr : Ordering.Result w F.base A k i hn hc m q := by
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

lemma bridge_floor (bound : Bounded F w cal₀ A Λ d M ε D Z n)
    (p : TraceOK w F.base A n) (lo : Scales.maximum w ≤ η) (o : Orientation q) (j : Ed q)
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

end Realizes

end
end CoulombR12.Volume
