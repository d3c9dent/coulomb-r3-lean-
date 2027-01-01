import CoulombR12.Strong.Rows
import CoulombR12.Strong.Single

/-! Global error estimate on the complementary event of the
R12 stopping tests, Section 12, step 3. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.FirstEquality
namespace CoulombR12.Strong
open Rates
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : IntervalBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
variable {t s : ℝ} {i₀ j₀ : Fin n} {M L N : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}
open CoulombR3.Section4.Rates (elementary edgeConst)

theorem average (r : Coordinates.Range) (B : IntervalBackground)
    (u : Passages.Graph.Settings) (D Z : ℝ) (dp : 0 < D)
    (hd : r.δ < τ) (hg : 4*r.γ < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : State n) (P : GroupSystem n)
      (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) {Λ : Finset ℝ},
      IsOrbit B y B.T P →
      Passages.Marks.Before B.toVlasovBackground P u.Tbar u.A u.ψ u.ε Λ →
      Passages.Graph.controlled r B.toVlasovBackground u D Z hn (labels hn hc) P.t₁ →
      Rows r B u.A C y P →
      (∑ i, error B y i ^ 2) ≤ (n:ℝ)^τ := by
  have q : 0 ≤ sqCost B := by unfold sqCost; positivity
  filter_upwards [Start.eventual_log_cost (2*sqCost B) (sub_pos.mpr hg),
    Start.eventual_log_cost (2*sqCost B*traceFee r B u.A*edgeConst D) (sub_pos.mpr hd)] with
      n v w y P hn hc Λ h b pr e
  have lg := (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast hn)).le
  have lp := zero_le_one.trans lg
  have pn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have tg := trace_nn u.ap r B
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => e.sq i).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  refine le_trans ?_ (elementary pn ((le_mul_of_one_le_right (by positivity) lg).trans v) w)
  have d := single dp h b pr
  gcongr

end
end CoulombR12.Strong
