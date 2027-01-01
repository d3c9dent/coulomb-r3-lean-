import CoulombR12.KeplerVolume.Step

/-! One-step velocity consistency away from the Kepler singularity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

def state (K : KeplerSolution) (s : ℝ) : PhasePoint := (K.z s,K.v s)

def slope (N ρ : ℝ) := |2/N| * (4/ρ^3)

lemma slope_nn (N : ℝ) (p : 0 < ρ) : 0 ≤ slope N ρ := by unfold slope;positivity

lemma steep (p : 0 < ρ) (a : ρ ≤ ‖x‖) (b : ρ ≤ ‖y‖) :
    ‖accel N x-accel N y‖ ≤ slope N ρ * ‖x-y‖ := by
  rw [accel,accel,←smul_sub,norm_smul,Real.norm_eq_abs,slope,mul_assoc]
  exact mul_le_mul_of_nonneg_left (probe_norm_coulombK_sub_le_of_ge p a b) (abs_nonneg _)

lemma rectangle {f : ℝ → R3} (int : IntervalIntegrable f volume a b)
    (h : ∀ s ∈ uIcc a b, ‖x-f s‖ ≤ M) :
    ‖(b-a) • x - ∫ s in a..b, f s‖ ≤ M*|b-a| := by
  rw [←intervalIntegral.integral_const,
    ←intervalIntegral.integral_sub intervalIntegrable_const int]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
    h _ (uIoc_subset_uIcc hs)

def accurate (K : KeplerSolution) (a b ε : ℝ) :=
  (∀ t ∈ uIcc a b, ‖K.v a-K.v t‖ ≤ ε) ∧
  (∀ t ∈ uIcc a b, ‖accel K.N (K.z a)-accel K.N (K.z t)‖ ≤ ε)

variable (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) (p : 0 < ρ)
    (lo : 2*ρ ≤ ‖K.z a‖) (good : ‖z-state K a‖ ≤ ρ)
    (acc : accurate K a b ε)

include ha hb p lo good acc in
lemma vel :
    ‖(kick K.N (b-a) z).2 - K.v b‖ ≤
      ‖z-state K a‖ + (slope K.N ρ * ‖z-state K a‖ + ε) * |b-a| := by
  let D := ‖z-state K a‖
  have m : ‖z.1-K.z a‖ ≤ D := le_max_left ..
  have c : ‖K.z a‖ ≤ ‖z.1-K.z a‖ + ‖z.1‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add ..
  have v := (steep (N:=K.N) p (show ρ ≤ ‖z.1‖ by change D ≤ ρ at good;linarith)
    (show ρ ≤ ‖K.z a‖ by linarith)).trans (mul_le_mul_of_nonneg_left m (slope_nn _ p))
  have f : ContinuousOn (fun t => accel K.N (K.z t)) (uIcc a b) :=
    (K.coulombK_z_cont.const_smul (2/K.N)).mono (uIcc_subset_Icc ha hb)
  have i := rectangle f.intervalIntegrable (fun t ht =>
    (norm_sub_le_norm_sub_add_norm_sub (accel K.N z.1) (accel K.N (K.z a)) _).trans
      (add_le_add v (acc.2 t ht)))
  change ‖z.2 + (b-a) • accel K.N z.1 - K.v b‖ ≤ _
  rw [show z.2 + (b-a) • accel K.N z.1 - K.v b =
    z.2-K.v a + ((b-a) • accel K.N z.1 - (K.v b-K.v a)) by abel,K.hv_int a ha b hb]
  exact (norm_add_le ..).trans (add_le_add (show ‖z.2-K.v a‖ ≤ D from le_max_right ..) i)

end
end CoulombR12.KeplerVolume
