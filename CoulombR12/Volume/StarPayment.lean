import CoulombR12.Volume.Star
import CoulombR12.Volume.Payment

/-! Pointwise change of one conditional time law, with the original sampling distribution. -/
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

theorem marginal (j : Ed q) (U : Set ℝ)
    (live : ∀ y v, (y,v) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      history P 0 = y ∧ τ y = P.t₁ ∧ Physical P ∧ Dates.Ready cal A w.p Λ d M P ∧
      ¬Marks.marked B A.ψ (edge H hn hc j.val) ∧
      ∀ e : Ed q, Ω y e = Dates.fresh B A w i M (edge H hn hc e.val)) :
    payment B (induced A τ o j U Ω) R f ≤
      ENNReal.ofReal (A.A*Real.log n) * payment B Ω R f := by
  unfold payment
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  by_cases h : ∃ v, (y,v) ∈ R
  · obtain ⟨v,hv⟩ := h
    obtain ⟨P,hn,hc,rfl,atStop,p,r,off,ev⟩ := live y v hv
    have fin (e) : IsFiniteMeasure (Ω (history P 0) e) := by
      rw [ev]
      exact Dates.fresh_finite r.setup _ _ _ _ _ _
    dsimp only [induced]
    have h : IsFiniteMeasure ((edge H hn hc j.val).dStar A.Tbar) :=
      ⟨lt_top_iff_ne_top.mpr (LocalEdge.dStar_finite _ p.zero)⟩
    rw [dTime_eq p (r.stop.trans B.hT_le_one) _ atStop,←singular A o j hn hc]
    apply weighted_replace _ _ ENNReal.ofReal_ne_top
    exact Measure.restrict_le_self.trans (by rw [ev]; exact star_bound r i off)
  have r : ∀ v, (y,v) ∉ R := not_exists.mp h
  simp [r]

end
end CoulombR12.Volume
