import CoulombR3.Section4.RatesRows
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

variable {t s : ℝ} {i₀ j₀ : Fin n}


lemma elementary {a b c : ℝ} (hp : 0 < N)
    (h : 2*a ≤ N^(τ-4*γ)) (g : 2*a*b*c * Real.log N ≤ N^(τ-δ)) :
    a * (N * Restoration.R (2*γ) N ^ 2 +
      b * (Real.log N / N) * (c * N ^ (1+δ))) ≤ N ^ τ := by
  have v : N * Restoration.R (2*γ) N ^ 2 = N^(4*γ) := by
    unfold Restoration.R
    rw [←Real.rpow_mul_natCast hp.le,mul_comm, ← Real.rpow_add_one hp.ne']
    norm_num
    ring_nf
  have w : b * (Real.log N / N) * (c * N ^ (1+δ)) = b*c*Real.log N * N^δ := by
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp
  rw [v,w]
  have l := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (4*γ))
  have r := mul_le_mul_of_nonneg_right g (Real.rpow_nonneg hp.le δ)
  rw [← Real.rpow_add hp,sub_add_cancel] at l r
  linarith

lemma average (r : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) (dp : 0 < D)
    (hd : r.δ < τ) (hg : 4*r.γ < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (y : State n) (P : GroupSystem n)
      (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      IsOrbit B y B.T P → Prepared r B A D Z M₀ hn hc → Rows r B A C y P →
      (∑ i, error B y i ^ 2) ≤ (n:ℝ)^τ := by
  have q : 0 ≤ sqCost B := by unfold sqCost; positivity
  filter_upwards [Start.eventual_log_cost (2*sqCost B) (sub_pos.mpr hg),
    Start.eventual_log_cost (2*sqCost B*traceFee r B A*edgeConst D) (sub_pos.mpr hd)] with
      n v w y P hn hc h pr e
  have lg := (one_lt_log_of_three_le (show (3:ℝ) ≤ n by exact_mod_cast hn)).le
  have lp := zero_le_one.trans lg
  have pn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have tg := trace_nn ap r B
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => e.sq i).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  refine le_trans ?_ (elementary pn ((le_mul_of_one_le_right (by positivity) lg).trans v) w)
  have d := edge_cost (h.track hn ap) pr dp lg
  gcongr

end
end CoulombR3.Section4.Rates
