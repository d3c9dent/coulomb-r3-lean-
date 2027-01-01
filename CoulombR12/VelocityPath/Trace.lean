import CoulombR12.Binned.Earn
import CoulombR3.Section3.SpeedRadius

/-! Trace bound at the velocity scale and the full vector remainder identity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph Binned
open VelocityTest (radExp Row)
open Restoration (R Rp single one_cont edgeX)
open Restore (Actual unpaid)
variable {e f : LocalEdge B} {Q h η : ℝ} {J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

def charge (w : Coordinates.Range) := 1+2*(bulkK0 w.β:ℝ)
lemma cp (w : Coordinates.Range) : 0 < charge w := by unfold charge;positivity

lemma base (nn : 1 ≤ (n:ℝ)) (mn : 0 ≤ M) : R (ρ/2) n ≤ (n:ℝ)^radExp M ρ := by
  unfold R radExp
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

lemma trace (rp : 0 < ρ) (cp : 0 < C) (dp : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ χ r : ℝ, r ≤ (n:ℝ)^χ →
      C * Real.sqrt (D*Real.log n*r/n) ≤ (n:ℝ)^radExp χ ρ := by
  filter_upwards [Restoration.trace_middle (half_pos rp) cp dp,eventually_ge_atTop 3] with n h l χ r z
  have n₃ : 3 ≤ (n:ℝ) := by exact_mod_cast l
  have nn : 1 ≤ (n:ℝ) := by linarith
  have np := zero_lt_one.trans_le nn
  have g := log_pos_of_three_le n₃
  have q := h 1 (Real.one_le_rpow nn (half_pos rp).le)
  rw [mul_one] at q
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) np.le)) cp.le) ?_
  rw [mul_div_right_comm,Real.sqrt_mul (by positivity),← mul_assoc,
    Real.sqrt_eq_rpow ((n:ℝ)^χ),←Real.rpow_mul np.le,show χ*((1:ℝ)/2) = χ/2 by ring]
  unfold radExp
  rw [show (-1+χ+ρ)/2 = -(1/2:ℝ)+ρ/2+χ/2 by ring,Real.rpow_add np]
  exact mul_le_mul_of_nonneg_right q (by positivity)


include tr in
lemma physical : Actual F.base B :=
  ⟨tr.orbit.physical,tr.first.mem.2,_,_,trial F.extended n,_,_,tr.orbit⟩

lemma decompose (h : Actual F.base B) {I : Finset (Fin n)} (no : i ∉ I)
    (ht : t ∈ Icc 0 B.t₁) :
    unpaid F.base B i t = bulkRemainderIntegral F.base B i I t +
      ∫ r in (0:ℝ)..t, ∑ j ∈ I, bulkPairForce B i j r := by
  have same (j) : bulkPairForce B i j = single B i j := by
    funext t; unfold bulkPairForce single edgeX; rw [h.ph.size]
  have u : uIcc 0 t ⊆ Icc 0 B.t₁ := uIcc_subset_Icc ⟨le_rfl,h.ph.nn⟩ ht
  simp_rw [same]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    ((one_cont h.ph i j).mono u).intervalIntegrable)]
  exact sub_eq_iff_eq_add.mp (Restore.from_zero h no ht)

end
end CoulombR12.VelocityPath
