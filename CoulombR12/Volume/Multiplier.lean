import CoulombR12.Volume.Payment

/-! Separate the weak-edge weight ratio from the Borel time-rate tensor before applying the Jacobian estimate. -/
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

/-- A multiplier depending on the sample can be replaced from below by a Borel one for
this one integral. The measurable section mass may be zero or infinite. -/
theorem multiplier {X : Type} [MeasurableSpace X] (μ : Measure X)
    {c h : X → ℝ≥0∞} (hc : ∀ x, 1 ≤ c x) (hm : Measurable h) :
    ∃ a : X → ℝ≥0∞, Measurable a ∧ a ≤ c ∧
      (∫⁻ x, c x * h x ∂μ) ≤ ∫⁻ x, a x * h x ∂μ := by
  obtain ⟨g,m,b,eq⟩ := exists_measurable_le_lintegral_eq μ (fun x => c x * h x)
  let a := fun x => max 1 (g x / h x)
  have ma : Measurable a := measurable_const.max (m.div hm)
  refine ⟨a,ma,fun x => max_le (hc x) (ENNReal.div_le_of_le_mul (b x)),?_⟩
  rw [eq]
  apply lintegral_mono
  intro x
  by_cases z : h x = 0
  · exact (b x).trans (by simp [z])
  by_cases e : h x = ⊤
  · have v : 1 ≤ a x := le_max_left ..
    exact le_trans (show g x ≤ 1 * h x by simp [e]) (mul_le_mul_left v _)
  exact le_trans (ENNReal.div_mul_cancel (b:=g x) z e).symm.le
    (mul_le_mul_left (le_max_right ..) _)

lemma reduced (B : VlasovBackground) [∀ e, SigmaFinite (μ₀ e)]
    {c : State n → ℝ≥0∞} (hc : ∀ y, 1 ≤ c y) (mr : MeasurableSet R) (h : Measurable f) :
    ∃ a : State n → ℝ≥0∞, Measurable a ∧ a ≤ c ∧
      total B μ₀ R (fun z => c z.1 * f z) ≤ total B μ₀ R (fun z => a z.1 * f z) := by
  let g := fun y => ∫⁻ t, R.indicator f (y,t) ∂Measure.pi μ₀
  have mg : Measurable g := (h.indicator mr).lintegral_prod_right'
  have e (k : State n → ℝ≥0∞) : total B μ₀ R (fun z => k z.1 * f z) =
      ∫⁻ y, k y * g y ∂iid B (Fin n) := by
    apply lintegral_congr
    intro y
    have mf : Measurable (fun t => R.indicator f (y,t)) :=
      (h.indicator mr).comp (measurable_const.prodMk measurable_id)
    unfold g
    rw [←lintegral_const_mul _ mf]
    apply lintegral_congr
    intro t
    by_cases u : (y,t) ∈ R <;> simp [u]
  obtain ⟨a,m,b,u⟩ := multiplier (iid B (Fin n)) hc mg
  exact ⟨a,m,b,by rw [e,e]; exact u⟩

end
end CoulombR12.Volume
