import CoulombR12.Volume.Bundle
import CoulombR3.Section2.RoughCutArray

/-! The time-product comparison is local to the admitting event and requires measurability only in the time variable. -/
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

def payment (B : VlasovBackground) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi (Ω y) ∂iid B (Fin n)

def weighed (p : Ed q → State n × ℝ → ℝ≥0∞)
    (f : State n × Times q → ℝ≥0∞) (z : State n × Times q) :=
  (∏ e, p e (z.1,z.2 e)) * f z

theorem weighed_meas (m : ∀ e, Measurable (p e)) (h : Measurable f) :
    Measurable (weighed p f) :=
  (Finset.measurable_prod _ (fun e _ => (m e).comp
    (measurable_fst.prodMk ((measurable_pi_apply e).comp measurable_snd)))).mul h

def Dominates (Ω : State n → Ed q → Measure ℝ) (μ₀ : Ed q → Measure ℝ)
    (p : Ed q → State n × ℝ → ℝ≥0∞) (y : State n) :=
  (∀ e, IsFiniteMeasure (Ω y e)) ∧
    ∀ e, Ω y e ≤ (μ₀ e).withDensity (fun t => p e (y,t))

theorem pay_le (B : VlasovBackground)
    [∀ e, SigmaFinite (μ₀ e)] (m : ∀ y e, Measurable fun t => p e (y,t)) (fin : ∀ e x, p e x ≠ ⊤)
    (mr : MeasurableSet R) (h : Measurable f)
    (dom : ∀ y v, (y,v) ∈ R → Dominates Ω μ₀ p y) :
    payment B Ω R f ≤ total B μ₀ R (weighed p f) := by
  apply lintegral_mono
  intro y
  by_cases a : ∃ v, (y,v) ∈ R
  · obtain ⟨v,hv⟩ := a
    obtain ⟨inst,d⟩ := dom y v hv
    let l : Ed q → ℝ → ℝ≥0∞ := fun e t => p e (y,t)
    have ml (e) : Measurable (l e) := m y e
    have le : Measure.pi (Ω y) ≤
        (Measure.pi μ₀).withDensity (fun v : Times q => ∏ e, l e (v e)) := by
      rw [←density_pi μ₀ l ml (fun e _ => fin e _)]
      exact rough_pi_mono (X:=fun _ => ℝ) _ _ d
    have mf : Measurable (fun t => R.indicator f (y,t)) :=
      (h.indicator mr).comp (measurable_const.prodMk measurable_id)
    refine (lintegral_mono' le (le_refl _)).trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_tensor ml) mf]
    apply lintegral_mono
    intro t
    simp only [Pi.mul_apply]
    by_cases b : (y,t) ∈ R
    · rw [indicator_of_mem b, indicator_of_mem b]; exact le_rfl
    rw [indicator_of_notMem b, indicator_of_notMem b,mul_zero]
  push Not at a
  simp only [indicator_of_notMem (a _),lintegral_zero,le_refl]

end
end CoulombR12.Volume
