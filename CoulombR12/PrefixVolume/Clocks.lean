import CoulombR12.PrefixVolume.Shells

/-! Physical clocks, modified clocks and the ordinary weight ratio. -/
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

lemma physical_eq (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Ed q) :
    Volume.physical B A τ o (history P 0) j = Dates.physical B A (edge H hn hc j.val) := by
  rw [Volume.physical,physical_edge _ _ o j,time_measure r₁.physical_copy
    (r₁.ends.trans B.hT_le_one) B A.Tbar A.A atStop]

lemma ordinary_ratio (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (events : Actual B A w i M q Ω hn hc) (j : Ed q) (off : ¬tagged F₀ q j) :
    ratio B A τ o Ω F₀ j (history P 0) =
      ENNReal.ofReal (Graph.ratio B A (edge H hn hc j.val) P.t₁) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  have tag := mt (r₁.tags hn hc j).mpr off
  let e := edge H hn hc j.val
  have m := h.data.setup.prefix_pos B A e ⟨h.data.date.le,le_rfl⟩
  rw [h.data.setup.real_end] at m
  change 0 < (Dates.physical B A e).real univ at m
  rw [ratio,ite_eq_right off,events,r₁.physical_eq atStop o hn hc,Dates.fresh,
    ite_eq_right tag,Dates.Schedule.restricted h.data.toSchedule tag,
    mul_div_cancel_right₀ _ m.ne',max_eq_right (h.data.setup.ratio_lb _ _ _ ⟨h.data.date.le,le_rfl⟩)]

end Presented

namespace Presented
include r₁

lemma dominates (sl : Dates.Slots w Λ d) (atStop : τ (history P 0) = P.t₁)
    (o : Orientation q) (ev : Actual B A w i M q Ω hn hc) (sh : OnShell L F₀ hn hc) :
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
    rw [Graph.budget,r₁.physical_copy.size,Volume.flat]
    exact div_le_div_of_nonneg_left (by positivity) (L.pos j) low
  have tm := r₁.physical_eq atStop o hn hc j
  unfold Volume.physical at tm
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

end Presented

include r₁ in
lemma Presented.weak_eq (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (ev : Actual B A w i M q Ω hn hc) :
    weakFactor B A τ o Ω F₀ (history P 0) =
      ∏ j : Ed q with ¬tagged F₀ q j,
        ENNReal.ofReal (Graph.ratio B A (edge H hn hc j.val) P.t₁) := by
  rw [weakFactor,Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases t : tagged F₀ q j
  · simp [ratio,t]
  rw [ite_eq_left t,r₁.ordinary_ratio atStop o ev j t]

end
end CoulombR12.PrefixVolume
