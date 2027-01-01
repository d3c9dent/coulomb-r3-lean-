import CoulombR12.Moments.Exposed

/-! Projection applies equally to actual pin times and to the physical median. Small primary height is controlled by total mass. -/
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

structure Allowed (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (d M : ℝ) (e : LocalEdge P) (x : ℝ) : Prop where
  outside : OpenEdge B u (Scales.params r l) e
  time : x ∈ domain u e
  usual : centred B u e → x ∈ band e (P.N^d)
  fixed : matched B u (Scales.params r l) e → x ∈ band e M
  near : recent B u r.p e → x ∈ neighbourhood B u e

lemma band_pin {F : Profile P e.left e.right} (q : F.Q = e.initialScale)
    (hx : x ∈ band e M) : |pin x-F.tau| ≤ M*F.h := by
  apply (projected x F.tau F.htau.1).trans
  rw [width_eq F q]
  exact hx

namespace Lane
include w

theorem by_median (op : OpenEdge B u (Scales.params r l) e) :
    Allowed B u r l d M e (median B u e) := by
  have a := median_mem w.data e
  have c (h : centred B u e) := w.middle_band op h a.2.2
  refine ⟨op,a.1,fun h => ?_,fun y => c (w.match_centre op y),fun y => (w.data.close _ y).center a.2.2⟩
  obtain ⟨F,q,_⟩ := w.data.cert e h.1
  have p : 0 < duration e := (width_eq F q) ▸ F.h_pos
  exact le_trans (c h) (mul_le_mul_of_nonneg_right w.data.span p.le)

theorem by_reading (op : OpenEdge B u (Scales.params r l) e) (eq : J.slot = l)
    (a : Reading B u r e J d M x) : Allowed B u r l d M e x := by
  subst l
  exact ⟨op,a.time,a.usual,fun y => a.fixed (w.match_centre op y) (Or.inr y.2),a.recentTime⟩

theorem by_choice (eq : J.slot = l) (req : Valid B u r f H b₀ J)
    (atTime : τ ∈ admitted B u r f H k b₀ d M Z J hn)
    (m : j₀ ∈ H.edgeSet) (out : ¬block B u r J.slot (f j₀)) :
    Allowed B u r l d M (f j₀) (τ j₀) := by
  subst l
  refine w.by_reading ?_ rfl (reading w.data atTime m out)
  exact fun tag => w.data.apart w.slots.support (w.slots.all _ w.index) req.gap m tag out

theorem absolute (hx : Allowed B u r l d M e x) :
    moment e (Icc 0 P.t₁) (pin x) ≤ amount e (Icc 0 P.t₁) := by
  have a := first_bound e w.data.setup.h0 measurableSet_Icc (Subset.refl _) (b:=1)
    (fun _ v => unit w.data v (valid_pin w.data hx.time))
  rwa [one_mul] at a

theorem low (iso : Isolated B e u.ε) (light : primary e ≤ P.N^(-u.ψ/100)) :
    amount e (Icc 0 P.t₁) ≤ cal.K3 * P.N^(-u.ψ/100) := by
  obtain ⟨F,q,f,_,_,t,g,_⟩ := w.data.cert e iso
  apply (peak_mass F).trans
  have c : F.K₃ = cal.K3 := (constants F t g f).2
  rw [c,F.peak_eq,q]
  exact mul_le_mul_of_nonneg_left light cal.pos3.le

theorem isolate (op : OpenEdge B u (Scales.params r l) e) (iso : Isolated B e u.ε)
    (nn : 0 ≤ K) (center : x ∈ band e K) :
    moment e (Icc 0 P.t₁) (pin x) ≤
      coeff cal K * angle e + B.T * cal.K3 * slack (Scales.params r l) P.N := by
  obtain ⟨F,q,f,_,_,t,g,_⟩ := w.data.cert _ iso
  apply (peak_first F nn (band_pin q center)).trans
  have c : F.K₃ = cal.K3 := (constants F t g f).2
  rw [theta_eq F q,c,t,f,Profile.ss,g,q]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.remaining op iso)
    (mul_nonneg B.hT.le cal.pos3.le))

end Lane

end
end CoulombR12.Moments
