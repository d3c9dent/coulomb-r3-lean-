import CoulombR12.Moments.Pin
import CoulombR3.Section3.MomentAdjacent

/-! Angular window estimates, including the moment outside the pin interval and the total charge on all adjacent edges. -/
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

theorem close (hx : Allowed B u r l d M e x) (h : matched B u (Scales.params r l) e) :
    |pin x-centre e| ≤ hν (Scales.params r l) P.N/16 ∧
    duration e ≤ P.N^(-3*(Scales.params r l).nu+(Scales.params r l).chi) ∧
    (∑ f ∈ e.neighbors, f.localD ({t | |t-centre e| ≤ hν (Scales.params r l) P.N/4} ∩
        Icc (-u.Tbar) B.T)) ≤ P.N^(-10*(Scales.params r l).chi) := by
  obtain ⟨F,q,_⟩ := w.data.cert _ h.1
  have a := w.angular.direct e h.1 h.2 (w.fast hx.outside)
  refine ⟨?_,a⟩
  have t := band_pin q (hx.fixed h)
  rw [width_eq F q] at t
  exact t.trans ((mul_le_mul_of_nonneg_left a.1
    (zero_le_one.trans w.data.paid.fixed)).trans w.limits.near)

theorem tail (hx : Allowed B u r l d M e x) (h : matched B u (Scales.params r l) e)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 P.t₁)
    (far : ∀ t ∈ E, hν (Scales.params r l) P.N/8 < |t-pin x|) :
    moment e E (pin x) ≤ hν (Scales.params r l) P.N/4 := by
  obtain ⟨F,q,f,_,_,t,g,th,_⟩ := w.data.cert _ h.1
  obtain ⟨near,a,_⟩ := w.close hx h
  have hp : 0 < hν (Scales.params r l) P.N := Real.rpow_pos_of_pos P.hN _
  have z := peak_outer F (D:=hν (Scales.params r l) P.N/16) (by positivity) near me sub
    (fun v hv => by linarith [far v hv]) (valid_pin w.data hx.time)
  have c : F.K₃ = cal.K3 := (constants F t g f).2
  have nt : 0 ≤ pulseTheta P.N F.p F.Q := by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ]
  rw [f,c,t,width_eq F q,Profile.ss,g,q] at z
  rw [q] at th nt
  apply z.trans
  have b := mul_le_mul_of_nonneg_left (w.remaining hx.outside h.1)
    (mul_nonneg B.hT.le cal.pos3.le)
  refine (add_le_add (le_trans ?_ w.limits.tail) (b.trans w.limits.err)).trans_eq (by ring)
  have hf : 0 < duration e := (width_eq F q) ▸ F.h_pos
  gcongr
  all_goals positivity [cal.tp,cal.cp]

theorem adjacent (hx : Allowed B u r l d M e x) (h : matched B u (Scales.params r l) e)
    (hs : t ≤ P.t₁) :
    ∑ g ∈ e.neighbors, amount g (PinMoment.window (Scales.params r l) (n:ℝ) t (pin x)) ≤
      (n:ℝ)^(-10*(Scales.params r l).chi) := by
  rw [←w.data.size]
  obtain ⟨near,_,z⟩ := w.close hx h
  refine le_trans ?_ z
  apply Finset.sum_le_sum
  intro g _
  rw [PinMoment.local_amount]
  refine amount_mono w.data.setup.h0 ?_ inter_subset_right
  intro y hy
  have d : 0 ≤ y ∧ y ≤ P.t₁ := ⟨hy.1.1,hy.1.2.trans hs⟩
  refine ⟨⟨?_,?_,?_⟩,d⟩
  · change |y-centre e| ≤ hν (Scales.params r l) P.N / 4
    have v : |y-pin x| ≤ hν (Scales.params r l) P.N/8 := hy.2
    linarith [abs_sub_le y (pin x) (centre e),abs_nonneg (pin x - centre e)]
  · linarith [d.1,u.tp]
  exact d.2.trans w.data.stop

end Lane

end
end CoulombR12.Moments
