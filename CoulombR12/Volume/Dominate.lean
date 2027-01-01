import CoulombR12.Volume.Bill

/-! A single mixed reference clock controls the conditional laws on every admitting fibre. -/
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

lemma scale_density (μ : Measure ℝ) {a : ℝ≥0∞} (ha : a ≠ ⊤) (f : ℝ → ℝ≥0∞) :
    μ.withDensity (fun x => a * f x) = a • μ.withDensity f :=
  withDensity_smul' a f ha

namespace Realizes
include r₁

lemma dominates (sl : Dates.Slots w Λ d) (atStop : τ (history P 0) = P.t₁)
    (o : Orientation q) (ev : Actual F.base A w i M q Ω hn hc) (sh : OnShell L F₀ hn hc) :
    Dominates Ω (clock q) (bill cal₀ A τ o Ω L F₀) (history P 0) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  constructor
  · intro j
    rw [ev]
    exact Dates.fresh_finite h.data.setup _ _ _ _ _ _
  intro j
  let e := edge H hn hc j.val
  rw [ev,clock]
  by_cases pair : paired q j
  · have tag := r₁.pair_tag j pair
    have low : L.speed j ≤ e.initialScale := (sh j tag).1.1
    simp only [pair,↓reduceIte,bill,ratio,tag,ask,one_mul,withDensity_const]
    rw [block_time _ _ _ ((r₁.pairs hn hc j).mp pair)]
    refine Measure.le_iff.mpr fun S _ => ?_
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [Graph.budget,r₁.physical_copy.size,flat]
    exact div_le_div_of_nonneg_left (by positivity) (L.pos j) low
  have tm := r₁.physical_eq atStop o hn hc j
  unfold physical at tm
  by_cases tag : tagged F₀ q j
  · obtain ⟨s,l⟩ := r₁.separate sl hn hc j tag pair
    have le := marked_time h.data s l (L.hp j) ((sh j tag).2 pair).1
      (mt (r₁.pairs hn hc j).mpr pair)
    rw [r₁.physical_copy.size] at le
    simp only [pair,↓reduceIte,bill,ratio,tag,ask,one_mul]
    rw [scale_density volume ENNReal.ofReal_ne_top,tm]
    exact le
  simp only [bill,r₁.ordinary_ratio atStop o ev j tag,ask,tag,pair,↓reduceIte]
  rw [scale_density volume ENNReal.ofReal_ne_top,tm]
  exact basic_time _ _ _ (mt (r₁.tags hn hc j).mpr tag)

end Realizes

end
end CoulombR12.Volume
