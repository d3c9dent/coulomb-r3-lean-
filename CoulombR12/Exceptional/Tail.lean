import CoulombR12.Exceptional.ScaleStep

/-! Uniform force tail for a genuine group. Summation is by induction
on a finite scale depth, without a logarithmic loss. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move

variable {N Q G : ℝ} {S : GroupSystem k} {i j : Fin k}


lemma small_speed (np : 0 < N) (qp : 0 < Q) (q : Q ≤ third N)
    (e : N*Q^2*p=1) : Q ≤ p := by
  apply le_of_mul_le_mul_left _ (show 0 < N * Q^2 by positivity)
  rw [e]
  calc N*Q^2*Q = N*Q^3 := by ring
    _ ≤ N*(third N)^3 := by gcongr
    _ = 1 := third_cube np

lemma top_layer (_o : Occ S n) (_ij : S.sim i j)
    (len : S.t₁-S.t₀ ≤ 1)
    (pp : 0 < p) (qp : 0 < Q) (e : S.N * Q^2*p=1) (q : Q ≤ third S.N) :
    (∫ t in S.J, cutForce S.N p (S.r i j t)) ≤ (1+16*n)*Q := by
  have np := S.hN
  have y := small_speed np qp q e
  have z : Q^2 / p ≤ Q := (div_le_iff₀ pp).mpr (by nlinarith)
  have c : IntegrableOn (fun _ => Q) S.J :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (setIntegral_mono_on (int_cut S i j pp) c measurableSet_Icc
    (fun t _ => (cut_maximum np pp e _).trans z)).trans ?_
  rw [setIntegral_const,smul_eq_mul,GroupSystem.J,Real.volume_real_Icc]
  exact mul_le_mul_of_nonneg_right ((max_le len zero_le_one).trans (by simp)) qp.le

theorem tail_scale (o : Occ S n) (ij : S.sim i j) (len : S.t₁-S.t₀ ≤ 1)
    (pp : 0 < p) (qp : 0 < Q) (e : S.N * Q^2*p=1) :
    (∫ t in S.J, cutForce S.N p (S.r i j t)) ≤ (1+16*n)*Q := by
  have l : 0 < third S.N := Real.rpow_pos_of_pos S.hN _
  obtain ⟨m,y⟩ := pow_unbounded_of_one_lt (Q/third S.N) (by norm_num : (1:ℝ)<2)
  have q := (div_lt_iff₀ l).mp y
  clear y
  induction m generalizing Q p with
  | zero =>
    rw [pow_zero,one_mul] at q
    exact top_layer o ij len pp qp e q.le
  | succ m ih =>
    rcases le_total Q (third S.N) with z|z
    · exact top_layer o ij len pp qp e z
    have q' : Q/2 < 2^m * third S.N := by rw [pow_succ] at q; linarith
    have f := ih (p:=4*p) (Q:=Q/2) (by positivity) (by positivity)
      (by linear_combination e) q'
    exact (scale_step o ij pp qp z e).trans (by linarith)

theorem tail (o : Occ S n) (ij : S.sim i j) (len : S.t₁-S.t₀ ≤ 1) :
    (∫ t in S.J, cutForce S.N (halfScale S.N) (S.r i j t)) ≤ (1+16*n)*quarter S.N :=
  tail_scale o ij len (Real.rpow_pos_of_pos S.hN _) (Real.rpow_pos_of_pos S.hN _)
    (quarter_eq S.hN).1

end Application

end Exceptional
end
end CoulombR12
