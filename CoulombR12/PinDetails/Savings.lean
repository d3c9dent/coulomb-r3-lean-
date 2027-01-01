import CoulombR12.PinDetails.Small

/-! A power saving uniform over all allowed measurements and both types of anchors. Adapted from Moments.budget. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1

open Moments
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

/-- Keep spare decay for every individual small moment. -/
def target (p : LocalTestParams) (N : ℝ) := N^(-3*p.chi/4)/4

structure Sharp (p : LocalTestParams) (cal : Calibration B) (u : Settings) (d N : ℝ) : Prop where
  small : u.A*Real.log N*N^(-1/10:ℝ) ≤ target p N
  weak : N^(-p.a/2) ≤ target p N
  low : cal.K3*N^(-u.ψ/100) ≤ target p N
  late : recentBudget N u.A p.sigma ≤ target p N
  peak : coeff cal (N^d)*N^(-p.chi) ≤ target p N/2
  err : B.T*cal.K3*slack p N ≤ target p N/2

theorem sharp (cal : Calibration B) (u : Settings)
    (hd : 0 < d) (p : LocalTestParams) (hp : d < p.nu/100000) (fine : p.nu ≤ u.ψ/10^8) :
    ∀ᶠ N : ℝ in atTop, Sharp p cal u d N := by
  have l := p.hlam_lt
  have w := p.hnu_lt
  have a := p.a_eq
  have chi : p.chi = p.nu/1000 := rfl
  have sg : p.sigma = p.lam/100 := rfl
  norm_num at l
  have cp := cal.cp
  have k := cal.pos3
  have ap := u.ap
  have nu := p.hnu_pos
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_budget (show (-1/10:ℝ) < -3*p.chi/4 by linarith) (show 0 ≤ 4*u.A by positivity) 1,
    Repeat.power (show -p.a/2 < -3*p.chi/4 by linarith) (by norm_num : (0:ℝ) ≤ 4),
    Repeat.power (show -u.ψ/100 < -3*p.chi/4 by linarith) (show 0 ≤ 4*cal.K3 by positivity),
    log_budget (show -(3/100:ℝ)+4*p.sigma < -3*p.chi/4 by linarith) (show 0 ≤ 16*u.A by positivity) 1,
    log_budget (show -(1/1000:ℝ) < -3*p.chi/4 by linarith) (show 0 ≤ 8*u.A by positivity) 1,
    Repeat.power (show d+ -p.chi < -3*p.chi/4 by linarith)
      (show 0 ≤ 8*((cal.c^3)⁻¹+cal.K3) by positivity),
    Repeat.power (show -3*p.nu/2 < -3*p.chi/4 by linarith) (show 0 ≤ 8*B.T*cal.K3 by positivity [B.hT])] with N hn lo weak low recent o off err
  have np : 0 < N := by linarith
  simp only [pow_one,Real.rpow_add np] at recent lo o off
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold target; linarith only [lo]
  · unfold target; linarith only [weak]
  · unfold target; linarith only [low]
  · unfold recentBudget target; linarith only [recent,o]
  · unfold target coeff
    have b := mul_le_mul_of_nonneg_right (Real.one_le_rpow (by linarith : 1 ≤ N) hd.le)
      (show 0 ≤ (cal.c^3)⁻¹*N^(-p.chi) by positivity)
    linarith only [off,b]
  · unfold target slack; linarith only [err]

theorem savings (p : LocalTestParams) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, target p N ≤ ε*N^(-p.chi/2) := by
  have b : -3*p.chi/4 < -p.chi/2 := by unfold LocalTestParams.chi; linarith [p.hnu_pos]
  filter_upwards [Repeat.power b (show 0 ≤ 1/(4*ε) by positivity)] with N h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  unfold target
  linarith

end
end CoulombR12.PinDetails
