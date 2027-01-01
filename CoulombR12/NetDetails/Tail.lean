import CoulombR12.NetDetails.Grid

/-! Absorbing all grid and scale choices. At the smallest allowed scale, n R² is exactly n^(2γ). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

variable {c : ℝ}

def speed (c γ : ℝ) (n : ℕ) : ℝ :=
  c*(n:ℝ)^(2*γ)*probeH n/probeLog n

theorem lowest (np : 0 < n) (γ : ℝ) :
    (n:ℝ)*((n:ℝ)^(-(1/2:ℝ)+γ))^2 = (n:ℝ)^(2*γ) := by
  have p : (0:ℝ) < n := by exact_mod_cast np
  rw [← Real.rpow_mul_natCast p.le]
  conv_lhs => lhs; rw [←Real.rpow_one (n:ℝ)]
  rw [←Real.rpow_add p]
  congr 1
  ring

theorem slow (np : 1 < n) (cp : 0 < c) (l : (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R) :
    12 * Real.exp (-(c*(n:ℝ)*R^2*probeH n/probeLog n)) ≤
      12 * Real.exp (-speed c γ n) := by
  have h := probeH_pos np
  have g := probeLog_pos np
  have p : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt np
  rw [speed,←lowest (Nat.zero_lt_of_lt np),←mul_assoc c (n:ℝ)]
  gcongr

theorem tail (dp : 0 < D) (cp : 0 < c) (gp : 0 < γ) (u : γ < 1/20) :
    ∀ᶠ n : ℕ in atTop,
      8*(n:ℝ)^61*Real.exp (D*(probeLog n)^2)*(12 * Real.exp (-speed c γ n)) ≤
        Real.exp ((D+1)*(probeLog n)^2 - speed c γ n) ∧
      Real.exp ((D+1)*(probeLog n)^2 - speed c γ n) ≤ Real.exp (-(n:ℝ)^γ) := by
  obtain ⟨m,w⟩ := probe_exists_N0_poly_mul_exp_le 96 (by norm_num) 61 D
  obtain ⟨k,h⟩ := probe_exists_N0_exp_mul_le gp u
    (show 0 ≤ D+1 by positivity) zero_lt_one cp
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 2] with n nm nk ns
  have p : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [sub_eq_add_neg,Real.exp_add]
  constructor
  · convert mul_le_mul_of_nonneg_right (w n nm) (Real.exp_pos (-speed c γ n)).le using 1
    unfold probeLog
    ring
    rfl
  have i := h n nk _ le_rfl (Real.rpow_le_rpow_of_exponent_le p (by linarith))
  rw [one_mul,mul_assoc (-c) (n:ℝ),lowest (show 0 < n by omega),neg_mul,neg_mul,neg_div] at i
  exact i

end
end CoulombR12.NetDetails
