import CoulombR12.Moments.Chord

/-! Cycle span controls the two physical medians and every intervening interquartile width. Outer requests can use a wider logarithmic bound. -/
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
structure Lag (B : VlasovBackground) (u : Settings) (a Δ : ℝ) (e j : LocalEdge P) : Prop where
  ordinary : ¬marked B u.ψ e
  heavy : P.N^(-a) < Dates.mass B u e
  order : Dates.mass B u e ≤ Dates.mass B u j
  test : Δ * Dates.mass B u e ≤ P.N^(-2*a)
  gap : |median B u j - median B u e| ≤ Δ
  width : quart B u j ≤ Δ

variable (ch : Chord B u a H hn hc C j₁)
    (lim : Limits (Scales.params r l) cal u k K d a P.N)

include w ch lim in
theorem lag (m : i₁ ∈ C) (ne : i₁ ≠ j₁) :
    Lag B u a (cycleSpan (times B u H hn hc) C ⟨j₁,ch.mem⟩)
      (edge H hn hc j₁) (edge H hn hc i₁) := by
  let q := times B u H hn hc
  have mono (j) : Monotone (q j) := clock_mono w _
  have hC : C.Nonempty := ⟨j₁,ch.mem⟩
  have ej := (span_controls mono hC ch.mem).2
  obtain ⟨b,ei⟩ := span_controls mono hC m
  have off := ch.off w lim m
  have out := ch.off w lim ch.mem
  refine ⟨out,ch.heavy.trans_eq (ch.real w lim ch.mem),ch.min_mass w lim m ne,?_,?_,?_⟩
  · rw [←ch.real w lim ch.mem]
    exact ch.span
  · have eq (j) (h : ¬marked B u.ψ (edge H hn hc j)) :
        median B u (edge H hn hc j) = q j (1/2) := by
      simp only [median,q,times,Function.comp_apply,clock,ite_eq_right h]
    rw [eq _ off,eq _ out,abs_le]
    change -(cycleRight q C hC-cycleLeft q C hC) ≤ _ ∧ _ ≤ cycleRight q C hC-cycleLeft q C hC
    constructor <;> linarith only [ei.1,ei.2,ej.1,ej.2]
  rw [←clock_width off]
  exact b

def Flexible (B : VlasovBackground) (u : Settings) (K : ℝ) (j : LocalEdge P) (x : ℝ) :=
  |x-median B u j| ≤ 2*K*Real.log P.N^2*quart B u j

theorem flexible (w : Lane cal u r Λ d M l P) (kp : 1 ≤ K)
    (m : x ∈ Dates.middle B u e) : Flexible B u K e x := by
  have z := (median_mem w.data e).2.1
  unfold Flexible
  refine le_trans ?_ (le_mul_of_one_le_left (quart_pos w.data.setup B u e) ?_)
  · rw [abs_le]
    unfold quart
    constructor <;> linarith [z.1,z.2,m.1,m.2]
  exact one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (one_lt_log_of_three_le w.data.setup.n₃).le)

end
end CoulombR12.Moments
