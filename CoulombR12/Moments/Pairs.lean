import CoulombR12.Moments.Small
import CoulombR12.Moments.Tail

/-! Two-copy bounds on the common prefix. The pin is shared but the two edge measures and prefix lengths may be different. -/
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

open CoulombR3.Section3.PinMoment (left right touching label_sum)
include w w'

lemma together : Copies P Q :=
  ⟨w.data.setup.h0,w'.data.setup.h0,w.data.size,w'.data.size⟩

lemma pair_off (hx : Allowed B u r l d M e x) (hy : Allowed B u r l d M e' x)
    (hyL : ¬ matched B u (Scales.params r l) e) (hyR : ¬ matched B u (Scales.params r l) e') :
    both e e' (common P Q) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).chi/2) := by
  have a := (first_mono w.data.setup.h0 (left (Q:=Q)) (Subset.refl _)).trans (w.off hx hyL)
  have b := (first_mono w'.data.setup.h0 (right (P:=P)) (Subset.refl _)).trans (w'.off hy hyR)
  rw [w.data.size] at a
  rw [w'.data.size] at b
  exact ((together w w').both_le e e' measurableSet_Icc (Subset.refl _) _).trans
    (by unfold threshold at *; linarith)

lemma pair_on (hx : Allowed B u r l d M e x) (hy : Allowed B u r l d M e' x)
    (hyL : matched B u (Scales.params r l) e) (hyR : matched B u (Scales.params r l) e') :
    both e e' (common P Q) (pin x) ≤ 4*constant cal M ∧
    both e e' (common P Q \ PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)) (pin x) ≤ hν (Scales.params r l) n := by
  have c := together w w'
  constructor
  · have a := (first_mono w.data.setup.h0 (left (Q:=Q)) (Subset.refl _)).trans (w.angular_first hx hyL)
    have b := (first_mono w'.data.setup.h0 (right (P:=P)) (Subset.refl _)).trans (w'.angular_first hy hyR)
    exact (c.both_le e e' measurableSet_Icc (Subset.refl _) _).trans (by linarith)
  let E := common P Q \ PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)
  have sub : E ⊆ common P Q := sdiff_subset
  have me : MeasurableSet E := measurableSet_Icc.diff (window_meas ..)
  have d (t) (h : t ∈ E) : hν (Scales.params r l) n/8 < |t-pin x| := not_le.mp fun u => h.2 ⟨h.1,u⟩
  have a := w.tail hx hyL me (sub.trans left) (by rw [w.data.size]; exact d)
  have b := w'.tail hy hyR me (sub.trans right) (by rw [w'.data.size]; exact d)
  rw [w.data.size] at a
  rw [w'.data.size] at b
  exact (c.both_le e e' me sub _).trans (by linarith)

lemma pair_charge {b : ℝ} (h : Dates.mass B u e ≤ P.N^b)
    (j : Dates.mass B u e' ≤ Q.N^b) :
    charge e e' (common P Q) ≤ 4*u.A*Real.log n*(n:ℝ)^b := by
  have a := (amount_bound w.data e (left (Q:=Q))).trans (mul_le_mul_of_nonneg_left h
    (mul_nonneg u.ap.le (log_pos_of_three_le w.data.setup.n₃).le))
  have b' := (amount_bound w'.data e' (right (P:=P))).trans (mul_le_mul_of_nonneg_left j
    (mul_nonneg u.ap.le (log_pos_of_three_le w'.data.setup.n₃).le))
  rw [w.data.size] at a
  rw [w'.data.size] at b'
  exact ((together w w').charge_le e e' measurableSet_Icc (Subset.refl _)).trans (by linarith)

lemma prescribed_charge (h : (e.dStar u.Tbar).real univ ≤ P.N^(-(Scales.params r l).a/2))
    (j : (e'.dStar u.Tbar).real univ ≤ Q.N^(-(Scales.params r l).a/2)) :
    charge e e' (common P Q) ≤ 4*(n:ℝ)^(-(Scales.params r l).a/2) := by
  have a := (amount_weak w.data e (left (Q:=Q))).trans h
  have b := (amount_weak w'.data e' (right (P:=P))).trans j
  rw [w.data.size] at a
  rw [w'.data.size] at b
  exact ((together w w').charge_le e e' measurableSet_Icc (Subset.refl _)).trans (by linarith)

end
end CoulombR12.Moments
