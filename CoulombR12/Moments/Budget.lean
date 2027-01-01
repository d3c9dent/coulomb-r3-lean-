import CoulombR12.Moments.Peak

/-! Small and large moment budgets, with half of each angular tail bound reserved for the separated secondary peak. -/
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

def coeff (cal : Calibration B) (M : ℝ) := (cal.c^3)⁻¹+M*cal.K3
def constant (cal : Calibration B) (M : ℝ) := coeff cal M * cal.theta + 1
def slack (p : LocalTestParams) (N : ℝ) := N^(-3*p.nu/2)

structure Budget (p : LocalTestParams) (cal : Calibration B) (u : Settings) (d M N : ℝ) : Prop where
  small : u.A*Real.log N*N^(-1/10:ℝ) ≤ threshold p N
  weak : N^(-p.a/2) ≤ threshold p N
  low : cal.K3*N^(-u.ψ/100) ≤ threshold p N
  late : recentBudget N u.A p.sigma ≤ threshold p N
  peak : coeff cal (N^d)*N^(-p.chi) ≤ threshold p N/2
  err : B.T*cal.K3*slack p N ≤ hν p N/8
  near : M*N^(-3*p.nu+p.chi) ≤ hν p N/16
  tail : 16*(cal.c^3)⁻¹*cal.theta*N^(-3*p.nu+p.chi)/(hν p N/16) ≤ hν p N/8

theorem budget (cal : Calibration B) (u : Settings) (hm : 1 ≤ M)
    (hd : 0 < d) (p : LocalTestParams) (hp : d < p.nu/100000) (fine : p.nu ≤ u.ψ/10^8) :
    ∀ᶠ N : ℝ in atTop, Budget p cal u d M N := by
  have l := p.hlam_lt
  have w := p.hnu_lt
  have a := p.a_eq
  have chi : p.chi = p.nu/1000 := rfl
  have sg : p.sigma = p.lam/100 := rfl
  norm_num at l
  have cp := cal.cp
  have tp := cal.tp
  have k := cal.pos3
  have mp : 0 < M := by linarith
  have ap := u.ap
  have nu := p.hnu_pos
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_budget (show (-1/10:ℝ) < -p.chi/2 by linarith) (show 0 ≤ 4*u.A by positivity) 1,
    Repeat.power (show -p.a/2 < -p.chi/2 by linarith) (by norm_num : (0:ℝ) ≤ 4),
    Repeat.power (show -u.ψ/100 < -p.chi/2 by linarith) (show 0 ≤ 4*cal.K3 by positivity),
    log_budget (show -(3/100:ℝ)+4*p.sigma < -p.chi/2 by linarith) (show 0 ≤ 16*u.A by positivity) 1,
    log_budget (show -(1/1000:ℝ) < -p.chi/2 by linarith) (show 0 ≤ 8*u.A by positivity) 1,
    Repeat.power (show d+ -p.chi < -p.chi/2 by linarith)
      (show 0 ≤ 8*((cal.c^3)⁻¹+cal.K3) by positivity),
    Repeat.power (show -3*p.nu/2 < -p.nu by linarith) (show 0 ≤ 8*B.T*cal.K3 by positivity [B.hT]),
    Repeat.power (show -3*p.nu+p.chi < -p.nu by linarith) (show 0 ≤ 16*M by positivity),
    Repeat.power (show -3*p.nu+p.chi < -p.nu+ -p.nu by linarith)
      (show 0 ≤ 2048*(cal.c^3)⁻¹*cal.theta by positivity)] with N hn lo weak low recent o off err near tail
  have np : 0 < N := by linarith
  simp only [pow_one,Real.rpow_add np] at recent lo o off tail
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold threshold; linarith
  · unfold threshold; linarith
  · unfold threshold; linarith
  · unfold recentBudget threshold; linarith
  · unfold threshold coeff
    have b := mul_le_mul_of_nonneg_right (Real.one_le_rpow (by linarith : 1 ≤ N) hd.le)
      (show 0 ≤ (cal.c^3)⁻¹*N^(-p.chi) by positivity)
    linarith
  · unfold hν slack; linarith
  · unfold hν; linarith
  unfold hν
  rw [div_le_iff₀ (by positivity),Real.rpow_add np]
  linarith

theorem allowance (p : LocalTestParams) (np : 1 ≤ N) :
    hν p N/8 ≤ threshold p N/2 ∧ hν p N/8 ≤ 1 := by
  have n := p.hnu_pos
  unfold threshold hν
  refine ⟨?_,by linarith [Real.rpow_le_one_of_one_le_of_nonpos np (neg_nonpos.mpr n.le)]⟩
  have a := Real.rpow_le_rpow_of_exponent_le np
    (show -p.nu ≤ -p.chi/2 by unfold LocalTestParams.chi; linarith)
  linarith

end
end CoulombR12.Moments
