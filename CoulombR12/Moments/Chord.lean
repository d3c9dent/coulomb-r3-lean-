import CoulombR12.Moments.Clocks

/-! A synchronized chord and its path have no marks, no enlarged weight and no angular chord. The hypotheses refer to graph weights and graph quantiles. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)
open CoulombR3.Section3.PinMoment (growth delay perPin perPin_nn edge
  left right synchronized loop_in beside pathIntegral)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
variable {Δ v₁ : ℝ} {i₀ : LocalEdge P}
    {C : Finset (Sym2 H.verts)} {j₁ i₁ : Sym2 H.verts}
def times (B : VlasovBackground) (u : Settings) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) := clock B u ∘ edge H hn hc

structure Chord (B : VlasovBackground) (u : Settings) (a : ℝ) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (C : Finset (Sym2 H.verts)) (j : Sym2 H.verts) : Prop where
  mem : j ∈ C
  loop : loopSet H.coe C
  heavy : P.N^(-a) < Graph.total B u (edge H hn hc j) P.t₁
  least : ∀ i ∈ C, i ≠ j →
    Graph.total B u (edge H hn hc j) P.t₁ ≤ Graph.total B u (edge H hn hc i) P.t₁
  span : cycleSpan (times B u H hn hc) C ⟨j,mem⟩ * Graph.total B u (edge H hn hc j) P.t₁ ≤ P.N^(-2*a)

variable (ch : Chord B u a H hn hc C j₁)
    (lim : Limits (Scales.params r l) cal u k K d a P.N)

namespace Chord
include ch
theorem inside (m : i₁ ∈ C) : embedEdge H i₁ ∈ H.edgeSet := by
  have s := loop_in ch.loop m
  induction i₁ using Sym2.inductionOn with
  | _ x y => exact s

theorem weight (m : i₁ ∈ C) :
    P.N^(-a) < Graph.total B u (edge H hn hc i₁) P.t₁ := by
  rcases eq_or_ne i₁ j₁ with rfl|h
  · exact ch.heavy
  exact ch.heavy.trans_le (ch.least _ m h)

include w
theorem span_small :
    cycleSpan (times B u H hn hc) C ⟨j₁,ch.mem⟩ ≤ P.N^(-a) := by
  have mono (j) : Monotone (times B u H hn hc j) := clock_mono w _
  have b := (span_controls mono ⟨j₁,ch.mem⟩ ch.mem).1
  have g := (sub_nonneg.mpr (mono j₁ (by norm_num : (1/4:ℝ) ≤ 3/4))).trans b
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos P.hN (-a))
  refine (mul_le_mul_of_nonneg_left ch.heavy.le g).trans (ch.span.trans_eq ?_)
  rw [←Real.rpow_add P.hN,show -a + -a = -2*a by ring]

include lim
theorem off (m : i₁ ∈ C) : ¬marked B u.ψ (edge H hn hc i₁) :=
  no_flag lim.time ((span_controls (q:=times B u H hn hc) (fun _ => clock_mono w _)
    ⟨j₁,ch.mem⟩ m).1.trans (span_small w ch))

theorem real (m : i₁ ∈ C) :
    Graph.total B u (edge H hn hc i₁) P.t₁ = Dates.mass B u (edge H hn hc i₁) :=
  exact_mass w (off w ch lim m) lim.caps (ch.weight m)

theorem min_mass (m : i₁ ∈ C) (ne : i₁ ≠ j₁) :
    Dates.mass B u (edge H hn hc j₁) ≤ Dates.mass B u (edge H hn hc i₁) := by
  rw [←real w ch lim m,←real w ch lim ch.mem]
  exact ch.least _ m ne

theorem not_angular : ¬matched B u (Scales.params r l) (edge H hn hc j₁) := by
  intro g
  obtain ⟨i,m,ne,b⟩ := beside (hn:=hn) (hc:=hc) ch.loop ch.mem
  have h := w.angular.adjacent _ g.1 g.2 _ b
  exact (lt_of_lt_of_le ((Real.rpow_lt_rpow_of_exponent_lt
    (by linarith [w.data.setup.n₃] : 1 < P.N) (above (Scales.params r l))).trans (high w g lim.threshold))
    (min_mass w ch lim m ne)).not_ge h

end Chord

end
end CoulombR12.Moments
