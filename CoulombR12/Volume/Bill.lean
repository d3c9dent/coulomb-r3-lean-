import CoulombR12.Volume.Ratio

/-! Split off the exact product of weak ratios and use Borel section densities. -/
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

def ask (cal : Calibration B) (A : Graph.Settings) (τ : State n → ℝ) (o : Orientation q)
    (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) (x : State n × ℝ) :=
  if paired q j then ENNReal.ofReal (flat B A n (L.speed j))
  else if tagged F₀ q j then ENNReal.ofReal (separateFactor cal A n (L.height j)) *
    density B A.Tbar A.A τ (o.child j) (o.father j) x
  else density B A.Tbar A.A τ (o.child j) (o.father j) x

def bill (cal : Calibration B) (A : Graph.Settings) (τ : State n → ℝ) (o : Orientation q)
    (Ω : State n → Ed q → Measure ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n)))
    (j : Ed q) (x : State n × ℝ) :=
  ratio B A τ o Ω F₀ j x.1 * ask cal A τ o L F₀ j x

lemma ask_meas (h : 0 < (n:ℝ)) (cal : Calibration B) (A : Graph.Settings)
    (mt : Measurable τ) (o : Orientation q) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) :
    Measurable (ask cal A τ o L F₀ j) := by
  have d := density_meas h B A.Tbar A.A mt (o.child j) (o.father j)
  unfold ask
  by_cases p : paired q j
  · simp only [p,↓reduceIte]; exact measurable_const
  by_cases t : tagged F₀ q j
  · simp only [p,t,↓reduceIte]; exact measurable_const.mul d
  simpa only [p,t,↓reduceIte] using d

lemma bill_meas (h : 0 < (n:ℝ)) (cal : Calibration B) (A : Graph.Settings)
    (mt : Measurable τ) (o : Orientation q) (Ω : State n → Ed q → Measure ℝ)
    (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (y : State n) (j : Ed q) :
    Measurable fun t => bill cal A τ o Ω L F₀ j (y,t) :=
  (measurable_const (a:=ratio B A τ o Ω F₀ j y)).mul ((ask_meas h cal A mt o L F₀ j).comp
    ((measurable_const (a:=y)).prodMk measurable_id))

lemma bill_fin (cal : Calibration B) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ)
    (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (j : Ed q) (x : State n × ℝ) :
    bill cal A τ o Ω L F₀ j x ≠ ⊤ := by
  refine ENNReal.mul_ne_top (ratio_fin B A τ o Ω F₀ j x.1) ?_
  unfold ask
  split
  · exact ENNReal.ofReal_ne_top
  split
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (density_fin _ _ _ _ _ _ _)
  exact density_fin _ _ _ _ _ _ _

lemma split_bill (cal : Calibration B) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (Ω : State n → Ed q → Measure ℝ)
    (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (f : State n × Times q → ℝ≥0∞) :
    weighed (bill cal A τ o Ω L F₀) f =
    fun z => weakFactor B A τ o Ω F₀ z.1 * weighed (ask cal A τ o L F₀) f z := by
  ext1 z
  simp only [weighed,bill,weakFactor,Finset.prod_mul_distrib,mul_assoc]

include r₁ in
lemma Realizes.weak_eq (atStop : τ (history P 0) = P.t₁) (o : Orientation q)
    (ev : Actual F.base A w i M q Ω hn hc) :
    weakFactor F.base A τ o Ω F₀ (history P 0) =
      ∏ j : Ed q with ¬tagged F₀ q j,
        ENNReal.ofReal (Graph.ratio F.base A (edge H hn hc j.val) P.t₁) := by
  rw [weakFactor,Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases t : tagged F₀ q j
  · simp [ratio,t]
  rw [ite_eq_left t,r₁.ordinary_ratio atStop o ev j t]

end
end CoulombR12.Volume
