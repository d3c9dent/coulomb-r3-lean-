import CoulombR12.Volume.Edges

/-! The separate-mark density uses the reciprocal of the marked height, with the initial speed cancelled before integration. -/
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

open Passages.Angles (from_weight)
variable {e : LocalEdge P} {ν h₀ q₁ : ℝ}

def separateFactor (cal : Calibration B) (A : Graph.Settings) (N h : ℝ) :=
  2*(A.A * Real.log N) * N^(Graph.inflation B A.ψ) / (cal.lower*h)

lemma separate_pos (cal : Calibration B) (A : Graph.Settings)
    (h : 3 ≤ N) (hp : 0 < h₀) :
    0 < separateFactor cal A N h₀ := by
  have n : 0 < N := by linarith
  unfold separateFactor
  positivity [log_pos_of_three_le h,A.ap,cal.lp]

lemma lower_peak (a : cal.Applies e) (h : 3 ≤ P.N) (A : Graph.Settings) :
    cal.lower * primary e ≤ A.A * Real.log P.N * Dates.mass B A e * e.initialScale := by
  have l := cal.lower_bound A.ap A.tp h e a
  obtain ⟨z,q,_⟩ := a
  rw [from_weight z q, mul_assoc] at l
  have lg := mul_pos A.ap (log_pos_of_three_le h)
  have m := (inv_mul_le_iff₀ lg).mp l
  have u := mul_le_mul_of_nonneg_right m z.hQ.le
  rw [mul_assoc cal.lower, mul_comm z.Wscale, ←z.Dscale_eq,z.peak_eq,q] at u
  exact u

lemma separate_cost (z : Dates.Ready cal A w.p Λ d M P)
    (sp : Extraction.Separate B A ν e) (le : d ≤ ν) (hp : 0 < h₀)
    (low : h₀ ≤ primary e) :
    Graph.budget B A.ψ e ≤ separateFactor cal A P.N h₀ * (Dates.physical B A e).real (Dates.band e M) := by
  have vp := z.setup.pos e
  have nn := z.setup.n₃
  have a := lower_peak (z.cert e (z.marks e sp.tag)) nn A
  have b := (mul_le_mul_of_nonneg_left low cal.lp.le).trans a
  have m := mul_le_mul_of_nonneg_left (Dates.substantial z sp le)
    (separate_pos cal A nn hp).le
  refine le_trans ?_ m
  unfold Graph.budget separateFactor
  have p := cal.lp
  have n := P.hN
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left b (Real.rpow_nonneg P.hN.le (Graph.inflation B A.ψ)),b]

end
end CoulombR12.Volume
