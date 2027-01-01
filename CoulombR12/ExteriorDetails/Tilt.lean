import CoulombR12.ExteriorDetails.Series

/-! The complete tilted support-size bound with the printed finite split and the exponential tail. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

/-- Quantifiers and logarithm absorption as in Section3.exterior_factorials.
Here the finite split sum itself lies between the tilted mass and N^ε. -/
theorem tilt (R : ℕ) {C₈ C₉ A : ℝ} (h8 : 0 ≤ C₈) (h9 : 0 ≤ C₉)
    (ha : 0 ≤ A) (hc : 0 < c) (ht : 0 ≤ T)
    (he : 0 < ε) (hs : C₉*T*C₈*A*Real.exp (244/c) ≤ ε/2) :
    ∀ᶠ N : ℝ in atTop,
    let n := ⌈c * Real.log N⌉₊
    let W := extWeightB R C₈ C₉ A (Real.log N) c T
    let x := C₈*A*Real.log N*Real.exp (244/c)
    (∑ i ∈ Finset.Icc 1 n, W i) ≤ (∑ i ∈ Finset.Icc 1 n, Real.exp (41*(i:ℝ)/c)*W i) ∧
    (∑ i ∈ Finset.Icc 1 n, Real.exp (41*(i:ℝ)/c)*W i) ≤ splitSum R x (C₉*T) ∧
    splitSum R x (C₉*T) ≤ N^ε := by
  let a := C₈*A*Real.exp (244/c)
  have a0 : 0 ≤ a := by unfold a; positivity
  let K := ((R:ℝ)+1)*(1+a)^(R+1)
  have k0 : 0 < K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), (isLittleO_log_rpow_rpow_atTop ((R+1:ℕ):ℝ)
    (half_pos he)).bound (inv_pos.mpr k0)] with N hn hl h
  have hn0 : 0 < N := by linarith
  have lp : 0 < Real.log N := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos lp _),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at h
  have hh := (le_inv_mul_iff₀ k0).mp h
  intro n W x
  have xp : 0 ≤ x := by unfold x;positivity
  have tp : 0 ≤ C₉*T := by positivity
  have hrew : ∀ n : ℕ,
      Real.exp (41 * (n : ℝ) / c) * extWeightB R C₈ C₉ A (Real.log N) c T n =
        x ^ n * walkLn R n (C₉ * T) := by
    intro n
    unfold extWeightB
    have hexp : Real.exp (41 * (n : ℝ) / c) * Real.exp (203 * (n : ℝ) / c) =
        Real.exp (244 / c) ^ n := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1; ring
    calc Real.exp (41 * (n : ℝ) / c) *
          ((C₈ * A * (Real.log N)) ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn R n (C₉ * T))
        = (C₈ * A * (Real.log N)) ^ n * (Real.exp (41 * (n : ℝ) / c) * Real.exp (203 * (n : ℝ) / c)) *
          walkLn R n (C₉ * T) := by ring
      _ = (C₈ * A * (Real.log N)) ^ n * Real.exp (244 / c) ^ n * walkLn R n (C₉ * T) := by rw [hexp]
      _ = x ^ n * walkLn R n (C₉ * T) := by rw [← mul_pow]
  refine ⟨Finset.sum_le_sum (fun i _ => le_mul_of_one_le_left ?_ ?_),?_,?_⟩
  · exact extWeightB_nonneg R h8 h9 ha lp.le ht i
  · exact Real.one_le_exp_iff.mpr (by positivity)
  · unfold W
    simp_rw [hrew]
    exact factorial_split R n xp tp
  refine (split_le R xp tp).trans ?_
  have hx : x = a*Real.log N := by unfold x a; ring
  have h1 : ((R:ℝ)+1)*(1+x)^(R+1) ≤ N^(ε/2) := by
    apply le_trans _ hh
    unfold K
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [hx]; positivity)
      (by rw [hx]; nlinarith) _) (by positivity)
  have h2 : Real.exp (C₉*T*x) ≤ N^(ε/2) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hs lp.le]
  simpa only [← Real.rpow_add hn0, add_halves] using
    mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hn0.le _)

end
end CoulombR12.ExteriorDetails
