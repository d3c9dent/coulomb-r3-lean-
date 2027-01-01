import CoulombR12.Moments.Forest

/-! R12 supplementary measurement. The moment at a freely chosen date is paid from its whole mass. -/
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

open CoulombR3.Section3.PinMoment (left right label_sum touching)

def ExtraDate (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (e : LocalEdge P) (x : ℝ) :=
  x ∈ domain u e ∧ ¬marked B u.ψ e ∧ ¬matched B u (Scales.params r l) e ∧
    (e.dStar u.Tbar).real univ ≤ threshold (Scales.params r l) P.N

def ForestDate (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (d M : ℝ) (e : LocalEdge P) (x : ℝ) :=
  Allowed B u r l d M e x ∨ ExtraDate B u r l e x

lemma ForestDate.main (a : ForestDate B u r l d M e x)
    (h : matched B u (Scales.params r l) e) : Allowed B u r l d M e x :=
  a.resolve_right fun z => z.2.2.1 h

include w in
lemma charged (a : ForestDate B u r l d M e x) (h : ¬matched B u (Scales.params r l) e) :
    moment e (Icc 0 P.t₁) (pin x) ≤ threshold (Scales.params r l) P.N := by
  rcases a with a|a
  · exact w.off a h
  have v := first_bound e w.data.setup.h0 measurableSet_Icc (Subset.refl _) (b:=1)
    (fun _ v => unit w.data v (valid_pin w.data a.1))
  rw [one_mul] at v
  exact v.trans ((amount_weak w.data e (Subset.refl _)).trans a.2.2.2)

include w w'

theorem extended (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (j : Sym2 (Fin n))
    (a : ForestDate B u r l d M (labels hn hc j) x) (b : ForestDate B u r l d M (labels hn hc' j) x)
    (same : matched B u (Scales.params r l) (labels hn hc j) ↔ matched B u (Scales.params r l) (labels hn hc' j)) :
    let e := labels hn hc j
    let f := labels hn hc' j
    let W := PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)
    (¬matched B u (Scales.params r l) e → both e f (common P Q) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).chi/2)) ∧
    (matched B u (Scales.params r l) e → both e f (common P Q) (pin x) ≤ 4*constant cal M ∧
      both e f (common P Q \ W) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).nu) ∧
      ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*(Scales.params r l).chi)) := by
  intro e f W
  constructor
  · intro h
    have a₀ := (first_mono w.data.setup.h0 (left (Q:=Q)) (Subset.refl _)).trans (charged w a h)
    have b₀ := (first_mono w'.data.setup.h0 (right (P:=P)) (Subset.refl _)).trans
      (charged w' b (mt same.mpr h))
    rw [w.data.size] at a₀
    rw [w'.data.size] at b₀
    exact ((together w w').both_le e f measurableSet_Icc (Subset.refl _) _).trans
      (by unfold threshold at a₀ b₀; dsimp [e,f]; linarith)
  intro h
  exact (forest w w' hn hc hc' j (a.main h) (b.main (same.mp h)) same).2 h

end
end CoulombR12.Moments
