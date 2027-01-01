import CoulombR12.Volume.Oriented
import CoulombR12.Volume.Product

/-! The iid marginal estimate at fixed tree times, without a regularity assumption on the projection. -/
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

def localI (g : Config (Ed q) → ℝ≥0∞) (v : Times q) := ∫⁻ z, g (pack v z) ∂(volume.prod volume)

def ForSlice (F : FlowData α σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z η : ℝ) (k b i : ℕ) (q : Branch H) (m : Mode H) (δ : Bool)
    (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (u : Times q → H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) :=
  ∀ y v, (y,v) ∈ R → ∃ P : GroupSystem n, history P 0 = y ∧
    Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v (u v) F₀ S₀ P ∧
    Fits o use v (scene q i v (u v) F₀ S₀) ∧
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (boxScaleP0 n η) P z → f (y,v) ≤ g (pack v z)

lemma Charts.join (a : Charts F w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : ForSlice F w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ R f g) (v : Times q) :
    (∫⁻ y, R.indicator f (y,v) ∂iid F.base (Fin n)) ≤
      cap F.base ^ Fintype.card H.verts * (price w F.base Z k b * localI g v) := by
  have p : Measurable (fun y => R.indicator f (y,v)) :=
    (mp.indicator mr).comp (measurable_id.prodMk measurable_const)
  apply exterior F.base H.verts p
  intro y
  let j := fun z : Phases H.verts => (fill y z,v)
  have jm : Measurable j := (fill_smooth y).continuous.measurable.prodMk measurable_const
  have h := jm mr
  have pg : Measurable (fun z => g (pack v z)) :=
    mg.comp (pack_measurable.comp (measurable_const.prodMk measurable_id))
  have eq : (fun z : Phases H.verts => R.indicator f (fill y z,v)) =
      (j ⁻¹' R).indicator (fun z => f (j z)) := by
    funext z; exact (Set.indicator_comp_right j).symm
  rw [eq,lintegral_indicator h]
  exact a.oriented (q:=q) (m:=m) (δ:=δ) (i:=i) (o:=o) (t₀:=u v) (v:=v) (a₀:=y) (use:=use)
    (F₀:=F₀) (S₀:=S₀) hη h (mp.comp jm) pg root (fun z h => live (fill y z) _ h)

end
end CoulombR12.Volume
