import CoulombR12.Outer.Sides
import CoulombR12.Moments.Lag

/-! Long or concentrated pulses keep their physical outer deciles. Both alternatives use constants fixed independently of edge and particle count. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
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
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)

def radius (cal : Calibration B) (u : Settings) (M : ℝ) :=
  max M ((B.T+u.Tbar)*(16*centralK cal)/cell B.T B.L0)

lemma radius_one (cal : Calibration B) (u : Settings) (m : 1 ≤ M) : 1 ≤ radius cal u M :=
  m.trans (le_max_left ..)

theorem long_band (app : cal.Applies e) (long : ¬short cal e) (u : Settings) (M : ℝ) :
    domain u e ⊆ band e (radius cal u M) := by
  obtain ⟨F,q,_,_,_,eq,_⟩ := app
  have b : centre e ∈ Icc 0 P.t₁ := F.htau
  have h : P.t₁ ≤ B.T := F.law.st.trans_eq eq
  have t : P.pulseInitialWindow e.left e.right u.Tbar ≤ u.Tbar := min_le_left ..
  have hp : 0 < duration e := F.h_pos.trans_eq (width_eq F q)
  have lp := (cell_spec B.hT B.hL0).1
  have u₀ : 0 < B.T+u.Tbar := add_pos B.hT u.tp
  have s : cell B.T B.L0 ≤ 16*centralK cal*duration e := by
    unfold short at long
    linarith only [long]
  intro x hx
  have a : |x-centre e| ≤ B.T+u.Tbar := by
    rw [abs_le]
    constructor <;> linarith only [h,hx.1,hx.2,b.1,b.2,t,u.tp]
  change |x-centre e| ≤ radius cal u M*duration e
  apply a.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ lp,mul_assoc]
  exact mul_le_mul_of_nonneg_left s u₀.le

def remove (cal : Calibration B) (u : Settings) (e : LocalEdge P) :=
  Isolated B e u.ε ∧ primary e < P.N^(-u.ψ/100) ∧ short cal e ∧ remote B u e

include w

theorem span_band (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (high : P.N^(-u.ψ/100) ≤ primary e) (weight : P.N^(-(1/10:ℝ)) ≤ Graph.total B u e P.t₁) :
    decile B u e ⊆ band e M :=
  w.middle_band (fun t => (off t).elim) ⟨iso,high,weight⟩

theorem retained (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (weight : P.N^(-(1/10:ℝ)) ≤ Dates.mass B u e) (keep : ¬remove cal u e) :
    decile B u e ⊆ band e (radius cal u M) := by
  by_cases short' : short cal e
  · have small : decile B u e ⊆ band e M := by
      by_cases low : primary e < P.N^(-u.ψ/100)
      · exact decile_band w.data w.changes iso (le_refl _) weight (fun y => keep ⟨iso,low,short',y⟩)
      exact span_band w off iso (le_of_not_gt low)
        (weight.trans (w.data.setup.physical w.data.test e))
    obtain ⟨F,q,_⟩ := w.data.cert _ iso
    have h : 0 ≤ duration e := F.h_pos.le.trans_eq (width_eq F q)
    intro x hx
    exact le_trans (show |x-centre e| ≤ M*duration e from small hx)
      (mul_le_mul_of_nonneg_right (le_max_left ..) h)
  exact (domain_sub w.data.setup B u e _ _).trans (long_band (w.data.cert _ iso) short' u M)


end
end CoulombR12.Outer
