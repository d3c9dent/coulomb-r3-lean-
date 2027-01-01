import CoulombR12.Moments.Lane

/-! Every nonpaired mark is fast. Its median and the full inner quantile interval are controlled by the same band as for ordinary high edges. -/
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

namespace Lane
include w

theorem fast (op : OpenEdge B u (Scales.params r l) e) :
    P.N^(-(1/3:ℝ)+(Scales.params r l).nu) ≤ e.initialScale := by
  by_cases tag : marked B u.ψ e
  · exact (op tag).speed.le
  exact (Real.rpow_le_rpow_of_exponent_le w.data.jump.one
    (add_le_add_right (smaller r l) _)).trans (faster w.data w.changes tag)

theorem remaining (op : OpenEdge B u (Scales.params r l) e) (iso : Isolated B e u.ε) :
    secondary e (cell B.T B.L0) ≤ slack (Scales.params r l) P.N := by
  by_cases tag : marked B u.ψ e
  · exact (op tag).tail
  exact (w.data.facts e tag iso).cap.trans (Real.rpow_le_rpow_of_exponent_le w.data.jump.one
    (by linarith [smaller r l,w.tiny,u.pp]))

theorem tag_centre (sep : Separate B u (Scales.params r l).nu e) : centred B u e := by
  have nn := w.data.jump.one
  have np := (Scales.params r l).hnu_pos
  refine ⟨w.data.marks _ sep.tag,
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith [u.pp])).trans sep.height.le,?_⟩
  rw [Graph.total,ite_eq_left sep.tag,Graph.budget]
  apply le_trans _ (le_div_self (by positivity [P.hN]) (w.data.setup.pos e) (min_le_left ..))
  exact Real.rpow_le_rpow_of_exponent_le nn (by
    have p : 0 ≤ inflation B u.ψ := by unfold inflation; positivity [u.pp]
    linarith)

theorem match_centre (op : OpenEdge B u (Scales.params r l) e) (heavy : matched B u (Scales.params r l) e) :
    centred B u e := by
  by_cases tag : marked B u.ψ e
  · exact w.tag_centre (op tag)
  have high : P.N^(-r.p.chi) ≤ angle e :=
    (Real.rpow_le_rpow_of_exponent_le w.data.jump.one
      (by unfold LocalTestParams.chi; linarith [smaller r l])).trans heavy.2
  exact (detectable w.data w.changes tag heavy.1 (Or.inr high)).1

theorem fixed_tail (op : OpenEdge B u (Scales.params r l) e) (c : centred B u e) :
    (physical B u e).real (band e M)ᶜ ≤ Dates.mass B u e / 100 := by
  by_cases tag : marked B u.ψ e
  · exact w.data.central (op tag)
      (w.slots.sizes.d_lt (w.index.trans (Nat.le_succ _))).le
  exact (Peak.tails w.data.setup w.data.paid (w.data.primary _ tag c) u).2

theorem middle_band (op : OpenEdge B u (Scales.params r l) e) (c : centred B u e) :
    core B u e (1/10) (9/10) ⊆ band e M := by
  have a := w.data.setup.omega B u e
  have s := w.fixed_tail op c
  have t : (band e M)ᶜ = {x | M * duration e < |x - centre e|} := by
    ext x; simp [band]
  rw [t] at s
  intro x hx
  have z := a.central (s.trans_lt (by unfold Dates.mass Dates.physical; linarith [a.pos])) hx
  change |x-centre e| ≤ M*duration e
  rw [abs_le]
  exact ⟨by linarith [z.1],by linarith [z.2]⟩

end Lane

end
end CoulombR12.Moments
