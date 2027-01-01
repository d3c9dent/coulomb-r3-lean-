import CoulombR12.Moments.Width
import CoulombR3.Section3.MomentPath

/-! A marked edge has interquartile width T/2 under the selection law. A sufficiently short heavy cycle therefore has no marks and pays the physical edge weights exactly. -/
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
structure Limits (p : LocalTestParams) (cal : Calibration B) (u : Settings) (k : ℕ)
    (K d a N : ℝ) : Prop where
  kp : 1 ≤ K
  width : 2*spread cal u ≤ K
  size : a < 1/10
  caps : a ≤ u.κ ∧ a ≤ 10*u.a
  time : N^(-a) < B.T/2
  threshold : N^(-p.chi) ≤ (u.A*Real.log N)⁻¹*cal.lower
  total : 4*(k:ℝ)*perPin p K u.A d a N ≤ N^(-3*a/2)

theorem limits (cal : Calibration B) (u : Settings) (p : LocalTestParams) (k : ℕ)
    (kp : 1 ≤ K) (kw : 2*spread cal u ≤ K) (hp : 0 < a) (c : a ≤ u.κ ∧ a ≤ 10*u.a)
    (lo : 10*d < a) (hi : a < p.chi/10000) :
    ∀ᶠ n : ℕ in atTop, Limits p cal u k K d a n := by
  have z := p.chi_le_ten_neg4
  have hl := p.hlam_lt
  norm_num at hl z
  have hs : p.sigma = p.lam/100 := rfl
  have pos := zero_lt_one.trans_le kp
  have ap := u.ap
  apply tendsto_natCast_atTop_atTop.eventually
  filter_upwards [eventually_ge_atTop (3:ℝ),cal.threshold u.ap p,
    (tendsto_rpow_neg_atTop hp).eventually (gt_mem_nhds (half_pos B.hT)),
    Repeat.power (show -p.chi/2 < -3*a/2 by linarith) (show 0 ≤ 3*(k:ℝ) by positivity),
    log_budget (show d + -2*a < -3*a/2 by linarith)
      (show 0 ≤ 12*(k:ℝ)*u.A*(1+2*K) by positivity) 3,
    log_budget (show -(3/100:ℝ)+4*p.sigma < -3*a/2 by linarith)
      (show 0 ≤ 24*(k:ℝ)*u.A by positivity) 1] with N hn bound time small heavy recent
  have np : 0 < N := by linarith
  refine ⟨kp,kw,by linarith,c,time,bound,?_⟩
  unfold perPin delay growth threshold
  rw [Real.rpow_add np] at heavy
  rw [pow_one] at recent
  linarith only [small,heavy,recent]

def clock (B : VlasovBackground) (u : Settings) (e : LocalEdge P) (p : ℝ) :=
  if marked B u.ψ e then B.T*p else edgeQ e B.T u.Tbar u.A P.t₁ p

theorem clock_eq {F : FlowData a T} (u : Settings) (f : Sym2 (Fin n) → LocalEdge P) :
    Monitor.quant F u f P.t₁ = clock F.base u ∘ f := rfl

include w in
theorem clock_mono (e : LocalEdge P) : Monotone (clock B u e) := by
  intro x y a
  by_cases tag : marked B u.ψ e
  · simp only [clock,ite_eq_left tag]
    exact mul_le_mul_of_nonneg_left a B.hT.le
  simp only [clock,ite_eq_right tag]
  exact (w.data.setup.omega B u e).mono P.t₁ a

theorem clock_width (off : ¬marked B u.ψ e) :
    clock B u e (3/4) - clock B u e (1/4) = quart B u e := by simp only [clock,ite_eq_right off,quart]

theorem no_flag (time : N^(-a) < B.T/2)
    (b : clock B u e (3/4) - clock B u e (1/4) ≤ N^(-a)) : ¬marked B u.ψ e := by
  intro tag
  simp only [clock,ite_eq_left tag] at b
  linarith

include w in
theorem exact_mass (off : ¬marked B u.ψ e) (c : a ≤ u.κ ∧ a ≤ 10*u.a)
    (lower : P.N^(-a) < Graph.total B u e P.t₁) :
    Graph.total B u e P.t₁ = Dates.mass B u e := by
  have t : a ≤ toll P.N e.initialScale u.κ u.a := by
    unfold toll; split; exact c.1; exact c.2
  rw [Graph.total,ite_eq_right off,raised] at lower ⊢
  have z := w.data.setup.real_end B u e
  refine (le_antisymm (le_of_not_gt ?_) (retain ..)).trans z
  intro large
  exact lower.not_ge ((boosted large).1.trans
    (Real.rpow_le_rpow_of_exponent_le w.data.jump.one (neg_le_neg t)))

end
end CoulombR12.Moments
