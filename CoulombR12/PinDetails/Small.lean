import CoulombR12.PinEstimates.Theorem

/-! The three small classes of first moments for every allowed time, with the full physical window. -/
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

include w in
theorem small (hx : Allowed B u r l d M e x)
    (cases : Dates.mass B u e ≤ P.N^(-1/10:ℝ) ∨
      (e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2) ∨
      (Isolated B e u.ε ∧ primary e ≤ P.N^(-u.ψ/100))) :
    moment e (Icc 0 P.t₁) (pin x) ≤
      u.A*Real.log P.N*P.N^(-1/10:ℝ)+P.N^(-r.p.a/2)+cal.K3*P.N^(-u.ψ/100) := by
  have np := P.hN
  have lp := log_pos_of_three_le w.data.setup.n₃
  have ht := u.ap
  have ck := cal.pos3
  apply (w.absolute hx).trans
  rcases cases with a|a|⟨iso,low⟩
  · exact ((amount_bound w.data e (Subset.refl _)).trans
      (mul_le_mul_of_nonneg_left a (by positivity))).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · exact ((amount_weak w.data e (Subset.refl _)).trans a).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  exact (w.low iso low).trans (le_add_of_nonneg_left (by positivity))

theorem window (p : LocalTestParams) (N s x : ℝ) :
    PinMoment.window p N s (pin x) =
      {t | t ∈ Icc 0 s ∧ |t-max x 0| ≤ N^(-p.nu)/8} := rfl

end
end CoulombR12.PinDetails
