import CoulombR12.Passages.Reference

/-! Make the normalization step independent of the concrete
representation of a physical pair. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}
 {B : Bounds}

theorem Condition.realize {S : GroupSystem k} {i j : Fin k}
    (w : Condition B P) (tp : 0 < T) (st : P.s ≤ T)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (h0 : S.t₀ = 0) (sim : S.sim i j)
    (hr : P.r = S.r i j) (hq : P.phaseScale = S.qScale i j) :
    ∃ F : Profile S i j, F.Q = S.qScale i j 0 ∧
      F.c = B.c/B.speedFactor ∧ F.C = B.hi*B.speedFactor ∧ F.Cq = B.speedFactor^2 ∧
      F.stop = T ∧ F.lag = cell T B.D ∧
      pulseTheta S.N F.p F.Q ≤ (B.H/2)*B.speedFactor^2 ∧ F.h ≤ B.M*B.speedFactor := by
  let F : Profile S i j := w.profile tp st hs hN h0 sim hr hq
  have z : F.p = P.r F.tau := by rw [hr]; rfl
  have m : F.tau ∈ Icc 0 P.s := by rw [hs]; exact F.htau
  have l : pulseTheta S.N F.p F.Q ≤ B.H/2 := by rw [z,← hN]; exact w.theta m
  refine ⟨F.withInitialSpeed,rfl,rfl,rfl,rfl,rfl,rfl,F.initial_theta l,?_⟩
  have y : F.p ≤ B.M*F.Q := z.trans_le (w.size m).2
  have a := (F.hq 0 (left_mem_Icc.mpr F.law.time)).1
  have r : F.Q ≤ S.qScale i j 0 * B.speedFactor := (div_le_iff₀ (zero_lt_one.trans_le F.hCq)).mp a
  have q : 0 < S.qScale i j 0 := F.withInitialSpeed.hQ
  apply (div_le_iff₀ q).mpr
  exact y.trans ((mul_le_mul_of_nonneg_left r B.mp.le).trans_eq (by rw [mul_comm (S.qScale i j 0),← mul_assoc]))

end Passages
end
end CoulombR12
