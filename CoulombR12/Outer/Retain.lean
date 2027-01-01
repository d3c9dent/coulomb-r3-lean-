import CoulombR12.Outer.Range

/-! The retained low-height exception supplies the same delay inequality as an interquartile pin. -/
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

def constant (cal : Calibration B) (u : Settings) (M : ℝ) :=
  max 1 (max (2*spread cal u) (radius cal u M*(2*spread cal u)))

theorem bound (cal : Calibration B) (u : Settings) (M : ℝ) :
    1 ≤ constant cal u M ∧ 2*spread cal u ≤ constant cal u M ∧
      radius cal u M*(2*spread cal u) ≤ constant cal u M :=
  ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

def delete (cal : Calibration B) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  remove cal u e ∨ (¬Isolated B e u.ε ∧ (e.dStar u.Tbar).real univ ≤ P.N^(-p.a/2))

include w

theorem flexible_pin (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (weight : P.N^(-(1/10:ℝ)) ≤ Dates.mass B u e) (keep : ¬remove cal u e)
    (hk : constant cal u M ≤ K) (m : x ∈ decile B u e) :
    Flexible B u K e x := by
  have a := retained w off iso weight keep
  have b : |x-centre e| ≤ radius cal u M*duration e := a m
  have c : |median B u e-centre e| ≤ radius cal u M*duration e :=
    a (median_mem w.data e).2.2
  have h : 0 ≤ radius cal u M := zero_le_one.trans (radius_one cal u w.data.paid.fixed)
  have g := mul_le_mul_of_nonneg_left (quart_width w iso) h
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((bound cal u M).2.2.trans hk) (sq_nonneg (Real.log P.N))) (quart_pos w.data.setup B u e)
  unfold Flexible
  linarith only [abs_sub_le x (centre e) (median B u e),abs_sub_comm (centre e) (median B u e),b,c,g,z]

theorem admitted_pin (off : ¬marked B u.ψ e)
    (h : a ≤ 1/10) (caps : a ≤ u.κ ∧ a ≤ 10*u.a)
    (weight : P.N^(-a) < Graph.total B u e P.t₁) (keep : ¬delete cal u r.p e)
    (hk : constant cal u M ≤ K) (weak' : weak B u r.p e)
    (m : x ∈ decile B u e) : Flexible B u K e x := by
  rcases weak' with ⟨iso,_⟩|cut
  · exact flexible_pin w off iso ((Real.rpow_le_rpow_of_exponent_le w.data.jump.one
      (neg_le_neg h)).trans (weight.le.trans_eq (exact_mass w off caps weight)))
      (fun q => keep (.inl q)) hk m
  exact (keep (.inr cut)).elim


end
end CoulombR12.Outer
