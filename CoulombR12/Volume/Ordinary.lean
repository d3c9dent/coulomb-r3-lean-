import CoulombR12.Volume.Theorem
import CoulombR3.Section3.VolumeLawControl

/-! Uniform ordinary laws, per-stamp mass, rotation symmetry and rough density for free pins and bridges. -/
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
open TreeVolume (refCost control_free control_bridge stamp_bound stamp)

def extent (w : Coordinates.Range) (B : VlasovBackground) := spanR B w.β + 4
def ceiling (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :=
  max 1 (max (FreePin.cost (infR B w.β) (spanR B w.β) B.T / A.A)
    (FreePin.Z 1 (extent w B) * refCost A.Tbar B.T (extent w B)))
def constant (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :=
  max 1 (max (FreePin.Cden (infR B w.β) (spanR B w.β) A.Tbar B.T A.A) (FreePin.Z 1 (extent w B)))

def ordinaryLaw (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (η : ℝ) (q : Branch H) (e : Ed q) :=
  volume.withDensity (ordinary w B A η q e)

lemma extent_pos (w : Coordinates.Range) (B : VlasovBackground) : 0 < extent w B := by
  unfold extent; linarith [(boundsR B w.β).1]

lemma price_eq (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (F₀ : Set (Sym2 (Fin n))) (e : Ed q) (out : ¬paired q e) :
    laws w cal A η L F₀ e =
      (if tagged F₀ q e then ENNReal.ofReal (separateFactor cal A n (L.height e)) else 1) •
        ordinaryLaw w B A η q e := by
  unfold laws law ordinaryLaw
  rw [clock,ite_eq_right out]
  unfold tariff
  by_cases p : tagged F₀ q e
  · simp only [out,p,↓reduceIte]
    exact withDensity_smul' (μ:=volume) (ENNReal.ofReal (separateFactor cal A n (L.height e)))
      (ordinary w B A η q e) ENNReal.ofReal_ne_top
  simp only [out,p,↓reduceIte,one_smul]
  rfl

structure OrdinaryFees (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (n : ℕ) : Prop where
  control : ∀ {H : Full n} (q : Branch H) {η : ℝ}, 0 ≤ η → η ≤ 1/18 → ∀ e : Ed q,
    TreeVolume.Control A.Tbar B.T (extent w B) (ceiling w B A) (constant w B A * Real.log n ^ 3)
      (ordinaryLaw w B A η q e)
  assigned : ∀ (h : 3 ≤ (n:ℝ)) (i : Fin (blockCount n)),
    (volume.withDensity (basicPin w B A n)) (stamp B.T h i) ≤
      ENNReal.ofReal (FreePin.cost (infR B w.β) (spanR B w.β) B.T / (blockCount n * A.A))

theorem ordinary_fees (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :
    ∀ᶠ n in atTop, OrdinaryFees w B A n := by
  have r := (boundsR B w.β).1
  have c := (boundsR B w.β).2
  have d := extent_pos w B
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (infR B w.β))] with n t l
  have f := (one_lt_log_of_three_le t).le
  have a : 1 ≤ constant w B A := le_max_left ..
  have k : constant w B A ≤ constant w B A * Real.log n ^ 3 :=
    le_mul_of_one_le_right (zero_le_one.trans a) (one_le_pow₀ f)
  have b₀ := (div_le_one (by linarith : 0 < (n:ℝ))).mpr l
  refine ⟨?_,fun h i => stamp_bound h c r (b₀.trans r) A.tp B.hT A.ap i⟩
  intro H q η lo hi e
  unfold ordinaryLaw ordinary
  by_cases y : lost q e
  · rw [ite_eq_left y]
    exact (control_bridge t r (radius_small (by linarith : 1 ≤ (n:ℝ)) lo hi).1 A.tp B.hT).weaken
      d le_rfl ((le_max_right ..).trans (le_max_right ..))
      (((le_max_right ..).trans (le_max_right ..)).trans k)
  rw [ite_eq_right y]
  have b := control_free t c r b₀ A.tp B.hT A.ap
  exact b.weaken d (by unfold extent; linarith) ((le_max_left ..).trans (le_max_right ..))
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (pow_nonneg (zero_le_one.trans f) _))

end
end CoulombR12.Volume
