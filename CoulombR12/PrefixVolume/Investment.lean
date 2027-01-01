import CoulombR12.PrefixVolume.Payment

/-! Full integration over initial data, changed clocks and representatives of the restored edges. -/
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

theorem Geometry.invest (a : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18) (sl : Dates.Slots w Λ d)
    (tr : TraceOK w B A n)
    (mt : Measurable τ) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : Accepted w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R f g) :
    payment B Ω R f ≤ cap B ^ Fintype.card H.verts * price w B Z k b *
      (expense q (bridgeCost w B A n η) * integrate (laws w cal₀ A η L F₀) g) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := a.large; omega)
  obtain ⟨c,mc,le,h⟩ := live.project sl pn mt mr mp
  refine h.trans ?_
  refine a.bundle (i:=i) (m:=m) (δ:=δ) (o:=o) (use:=use) (u:=u) (F₀:=F₀) (S₀:=S₀)
    lo mr ((mc.comp measurable_fst).mul (weighed_meas (ask_meas pn cal₀ A mt o L F₀) mp))
    mg root (clock q) (tariff_meas w cal₀ A η L F₀) (tariff_fin w cal₀ A η L F₀) ?_
  intro y v h
  obtain ⟨P,hn,hc,rfl,t,r,l,ev,sh,s⟩ := live y v h
  refine ⟨P,rfl,r,l,?_⟩
  intro z e
  have p := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => r.cost lo hu (bounded w cal₀ A Λ d M ε D Z n) tr t sh e j)
  rw [Finset.prod_mul_distrib,charges] at p
  have d := le (history P 0)
  rw [r.weak_eq t o ev] at d
  have e' := le_trans (mul_le_mul_left d (f (history P 0,v))) (s z e)
  simp only [Pi.mul_apply,Function.comp_apply,weighed,chargePins]
  rw [mul_left_comm,←mul_assoc (expense _ _)]
  exact mul_le_mul' p e'

end
end CoulombR12.PrefixVolume
