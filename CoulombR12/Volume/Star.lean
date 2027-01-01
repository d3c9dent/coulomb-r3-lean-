import CoulombR12.Volume.Flexible
import CoulombR3.Section3.VolumeExtraPrice

/-! Replace any ordinary time law by D-star or a restriction thereof. -/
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

open TreeVolume (Orientation Config dTime dTime_eq d_swap weighted_replace)
variable {o : Orientation q} {τ : State n → ℝ} {Ω : State n → Ed q → Measure ℝ}
    {e : LocalEdge P} {R : Set (State n × Times q)}
    {f : State n × Times q → ℝ≥0∞} {g : Config (Ed q) → ℝ≥0∞}

theorem singular (A : Graph.Settings) (o : Orientation q) (j : Ed q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    (edge H hn hc j.val).dStar A.Tbar =
      P.pulseDStarMeasure (o.child j) (o.father j) A.Tbar := by
  rw [o.names]
  let i₀ := (o.child j).val
  let j₀ := (o.father j).val
  change (labels hn hc s(i₀,j₀)).dStar _ = _
  rw [LocalEdge.dStar]
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₀,j₀) (by simpa using o.ne j)) with f|f
  · rw [f.1,f.2]
  rw [f.1,f.2,d_swap]

theorem star_bound (r : Dates.Ready cal A w.p Λ d M P) (i : ℕ)
    (off : ¬Marks.marked B A.ψ e) :
    e.dStar A.Tbar ≤ ENNReal.ofReal (A.A*Real.log n) • Dates.fresh B A w i M e := by
  have h := r.setup
  let _ := (h.omega B A e).finite
  let _ := h.finite B A e P.t₁
  have m : (e.omega B.T A.Tbar A.A).withDensity (fun t => ENNReal.ofReal (e.hatQ t)) ≤
      e.omega B.T A.Tbar A.A := by
    apply le_trans (b:=(e.omega B.T A.Tbar A.A).withDensity (fun _ => 1))
    · apply withDensity_mono
      filter_upwards with t
      exact ENNReal.ofReal_le_one.mpr (min_le_left ..)
    rw [withDensity_const,one_smul]
  refine (e.dStar_dom h.h0 B.hT A.tp A.ap h.n₃).trans ?_
  intro U
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,r.size]
  apply mul_le_mul_right
  apply (m U).trans
  rw [Dates.fresh,ite_eq_right off]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (Dates.physical B A e).real U ≤ (Graph.law B A e P.t₁).real U
  rw [Dates.Schedule.restricted r.toSchedule off]
  exact le_mul_of_one_le_left measureReal_nonneg (h.ratio_lb _ _ _ ⟨r.date.le,le_rfl⟩)

def induced (A : Graph.Settings) (τ : State n → ℝ) (o : Orientation q) (j : Ed q)
    (U : Set ℝ) (Ω : State n → Ed q → Measure ℝ) (y : State n) :=
  update (Ω y) j ((dTime A.Tbar τ (o.child j) (o.father j) y).restrict U)

end
end CoulombR12.Volume
