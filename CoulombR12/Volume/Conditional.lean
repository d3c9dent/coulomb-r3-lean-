import CoulombR12.Volume.Separate
import CoulombR12.Volume.Direction

/-! Comparison with the original physical pulse after conditioning on a central interval. The atom is retained exactly. -/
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

open MeasureTheory.Measure
variable {e : LocalEdge P} {ν h₀ : ℝ}

theorem marked_time (z : Dates.Ready cal A w.p Λ d M P)
    (sp : Extraction.Separate B A ν e) (le : d ≤ ν) (hp : 0 < h₀)
    (low : h₀ ≤ primary e) (u : ¬Extraction.block B A w i e) :
    Dates.fresh B A w i M e ≤
      ENNReal.ofReal (separateFactor cal A P.N h₀) • Dates.physical B A e := by
  let _ := (z.setup.omega B A e).finite
  have h := ENNReal.ofReal_le_ofReal (separate_cost z sp le hp low)
  rw [ENNReal.ofReal_mul (separate_pos cal A z.setup.n₃ hp).le,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  rw [Dates.fresh,ite_eq_left sp.tag,ite_eq_right u]
  refine Measure.le_iff.mpr fun T _ => ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_assoc,Pins.times_cond _ (Dates.band_meas ..)]
  exact mul_le_mul_right (measure_mono inter_subset_right) _

lemma block_time (B : VlasovBackground) (A : Graph.Settings) (M : ℝ)
    (p : Extraction.block B A w i e) :
    Dates.fresh B A w i M e = ENNReal.ofReal (Graph.budget B A.ψ e) • Measure.dirac 0 := by
  rw [Dates.fresh,ite_eq_left p.1,ite_eq_left p]

lemma basic_time (B : VlasovBackground) (A : Graph.Settings) (M : ℝ)
    (p : ¬Marks.marked B A.ψ e) :
    Dates.fresh B A w i M e ≤
      ENNReal.ofReal (Graph.ratio B A e P.t₁) • Dates.physical B A e := by
  rw [Dates.fresh,ite_eq_right p,Graph.law,ite_eq_right p]
  refine Measure.le_iff.mpr fun T _ => ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self T) _

end
end CoulombR12.Volume
