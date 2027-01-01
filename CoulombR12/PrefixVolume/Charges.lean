import CoulombR12.PrefixVolume.Clocks

/-! Pointwise charges, with one power of N in the denominator per edge. -/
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
lemma ordinary_price (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18)
    (bound : Bounded w cal₀ A Λ d M ε D Z n) (tr : TraceOK w B A n)
    (atStop : τ (history P 0) = P.t₁)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P z₂)
    (j : Ed q) (out : ¬paired q j) :
    priceAt B A τ o j (history P 0,v) ≤
      TreeVolume.charge q (bridgeCost w B A n η) j *
        ordinary w B A η q j (v j,z₂.1 j) := by
  rw [ordinary]
  by_cases l : lost q j
  · rw [ite_eq_left l]
    exact r₁.lost_edge lo hu bound tr atStop rel j l
  have keep := not_not.mp l
  rw [ite_eq_right l,TreeVolume.charge,ite_eq_right l,mul_one,rel.kept j keep,
    datum,ite_eq_right (fun p => out p.1)]
  exact r₁.free_edge bound atStop o j

lemma cost (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18)
    (bound : Bounded w cal₀ A Λ d M ε D Z n) (tr : TraceOK w B A n)
    (atStop : τ (history P 0) = P.t₁) (sh : OnShell L F₀ hn hc)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P z₂)
    (j : Ed q) :
    ask cal₀ A τ o L F₀ j (history P 0,v j) ≤
      TreeVolume.charge q (bridgeCost w B A n η) j *
        Volume.tariff w cal₀ A η L F₀ j (v j,z₂.1 j) := by
  rw [ask,Volume.tariff]
  by_cases pair : paired q j
  · have p : 0 < (n:ℝ) := by linarith [r₁.size]
    have nl : ¬lost q j := fun h => h (r₁.kept j pair)
    rw [ite_eq_left pair,ite_eq_left pair,packed,ite_eq_left (r₁.block_bound bound sh rel j pair),
      TreeVolume.charge,ite_eq_right nl,mul_one,← ENNReal.ofReal_mul (inv_nonneg.mpr p.le),
      inv_mul_cancel_left₀ p.ne']
  rw [ite_eq_right pair,ite_eq_right pair]
  have z := r₁.ordinary_price lo hu bound tr atStop rel j pair
  by_cases tag : tagged F₀ q j
  · rw [ite_eq_left tag,ite_eq_left tag,mul_left_comm]
    exact mul_le_mul_right z _
  rw [ite_eq_right tag,ite_eq_right tag]
  exact z

end Presented

end
end CoulombR12.PrefixVolume
