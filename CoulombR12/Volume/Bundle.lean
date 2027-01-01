import CoulombR12.Volume.Join
import CoulombR12.Volume.Tensor

/-! Integrate all time slices for a product of arbitrary sigma-finite time laws. This includes packed atoms and arbitrary subsets of the tree. -/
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

def total (B : VlasovBackground) (μ₀ : Ed q → Measure ℝ) (R : Set (State n × Times q))
    (f : State n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi μ₀ ∂iid B (Fin n)

theorem Charts.bundle (a : Charts F w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (μ₀ : Ed q → Measure ℝ) [∀ e, SigmaFinite (μ₀ e)]
    (md : ∀ e, Measurable (ρ e)) (fin : ∀ e y, ρ e y ≠ ⊤)
    (live : ForSlice F w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ R f
      (fun y => K * chargePins ρ g y)) :
    total F.base μ₀ R f ≤ cap F.base ^ Fintype.card H.verts * price w F.base Z k b *
      (K * integrate (law μ₀ ρ) g) := by
  have : SFinite ((volume : Measure (Phases (Ed q))).prod (volume : Measure PhasePoint)) := by
    have e : SigmaFinite (volume : Measure (Phases (Ed q))) := by
      change SigmaFinite (Measure.pi fun _ : Ed q => (volume : Measure PhasePoint))
      have : ∀ _ : Ed q, SigmaFinite (volume : Measure PhasePoint) := fun _ => by infer_instance
      infer_instance
    infer_instance
  have mdg := charged md mg
  have hg : Measurable (localI (q:=q) (chargePins ρ g)) :=
    (mdg.comp pack_measurable).lintegral_prod_right'
  have h : (∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi μ₀ ∂iid F.base (Fin n)) =
      ∫⁻ t, ∫⁻ y, R.indicator f (y,t) ∂iid F.base (Fin n) ∂Measure.pi μ₀ :=
    lintegral_lintegral_swap (f:=fun y t => R.indicator f (y,t)) (mp.indicator mr).aemeasurable
  have hm : Measurable (fun v => K * localI (q:=q) (chargePins ρ g) v) := measurable_const.mul hg
  unfold localI at hg hm
  unfold total
  rw [h,separate μ₀ md fin mg,←lintegral_const_mul _ hg,
    ←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro v
  refine (a.join hη mr mp (measurable_const.mul mdg) root live v).trans_eq ?_
  unfold localI
  have h : Measurable (pack v) := pack_measurable.comp (measurable_const.prodMk measurable_id)
  have hz : Measurable fun z => chargePins ρ g (pack v z) := mdg.comp h
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ hz,mul_assoc]

end
end CoulombR12.Volume
