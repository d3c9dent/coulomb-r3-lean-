import CoulombR12.VelocityDetails.Rows

/-! Keep the factor of two in dyadic localization and prove the asymptotic lower endpoint and the strict 3/10 bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VelocityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (logOK Row radExp)
open Binned (Bound Near Pair near wt_le)
variable {N γ ν : ℝ}

def scale (N M ρ : ℝ) := N^(-(1/2:ℝ))*N^((M+ρ)/2)

theorem eq_scale (np : 0 < N) : scale N M ρ = N^radExp M ρ := by
  unfold scale radExp
  rw [←Real.rpow_add np]
  congr 1;ring

theorem dyadic (np : 0 < N) (test : N^(1-ρ)*Q^2 ≤ 2*N^M) :
    Q ≤ Real.sqrt 2*scale N M ρ := by
  rw [eq_scale np]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_mul_natCast np.le]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np (1-ρ))
  rw [mul_left_comm,←Real.rpow_add np,show 1-ρ+radExp M ρ*(↑(2:ℕ):ℝ)=M by
    unfold radExp;push_cast;ring]
  exact test

theorem lower (nn : 1 < N) (test : N^(1-ρ)*Q^2 ≤ 2*N^M)
    (speed : N^(-(1/3:ℝ)) ≤ Q) (lg : 2 ≤ N^η) :
    1/3-η ≤ M+ρ := by
  have np := zero_lt_one.trans nn
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) speed 2)
    (Real.rpow_nonneg np.le (1-ρ))).trans
      (test.trans (mul_le_mul_of_nonneg_right lg (by positivity)))
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np] at h
  by_contra! z
  exact (Real.rpow_lt_rpow_of_exponent_lt nn (by push_cast;linarith :
    η+M < 1-ρ+(-(1/3:ℝ))*(↑(2:ℕ):ℝ))).not_ge h

theorem localization (row : Row p ρ h) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (M Q : ℝ), (n:ℝ)^(1-ρ)*Q^2 ≤ 2*(n:ℝ)^M →
      (n:ℝ)^(-(1/3:ℝ)) ≤ Q →
      Q ≤ Real.sqrt 2*scale n M ρ ∧ 1/3-η ≤ M+ρ ∧ 3/10 < M := by
  have l : 0 < min η (1/100:ℝ) := lt_min ep (by norm_num)
  filter_upwards [((tendsto_rpow_atTop l).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 1] with n z nn M Q test sp
  have b := lower nn test sp (show 2 ≤ (n:ℝ)^min η (1/100:ℝ) from z)
  exact ⟨dyadic (zero_lt_one.trans nn) test,
    by linarith [min_le_left η (1/100:ℝ)],by linarith [min_le_right η (1/100:ℝ),row.high]⟩

end
end CoulombR12.VelocityDetails
