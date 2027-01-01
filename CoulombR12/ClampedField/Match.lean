import CoulombR12.ClampedField.Orient

/-! For the actual signed clock the glued acceleration agrees with the time-dependent cutoff at the integrated position. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

lemma outgoing (σ : ℝ) (ht : t ∈ Icc 0 H) (u : R3) :
    P.speed a₀ y h σ (σ+t) u = P.dVel a₀ y h t u := by
  rw [speed,P.rate_after a₀ y h (show σ ≤ σ+t by linarith [ht.1]),
    add_sub_cancel_left,P.evaluated_vel a₀ y h ht]

lemma incoming (σ : ℝ) (ht : t ∈ Icc 0 H) (u : R3) :
    P.speed a₀ y h σ (σ-t) u = -P.dVel a₀ y h t (-u) := by
  rw [speed,P.rate_before a₀ y h (sub_le_self σ ht.1),
    sub_sub_cancel,P.evaluated_vel a₀ y h ht,smul_neg]
  abel

lemma position_after (ht : t-σ ∈ Icc 0 H) (u : R3) :
    P.solution a₀ y h σ t u = P.pos a₀ y h (t-σ) u := by
  rw [solution,forward_interval,pos]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun s hs => P.outgoing a₀ y h σ ⟨hs.1,hs.2.trans ht.2⟩ u

lemma position_before (ht : σ-t ∈ Icc 0 H) (u : R3) :
    P.solution a₀ y h σ t u = P.pos a₀ y h (σ-t) (-u) := by
  rw [solution,intervalIntegral.integral_symm,backward_interval,pos,←intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  dsimp only
  rw [P.incoming a₀ y h σ (t:=s) ⟨hs.1,hs.2.trans ht.2⟩,neg_neg]

theorem matched (ht : |t-σ| ≤ H) (u : R3) :
    P.aroundPin a₀ y h σ t u =
      P.n⁻¹ • cutoff (P.c*(P.p+P.q*|t-σ|)) (P.solution a₀ y h σ t u) := by
  rcases le_total σ t with g|g
  · rw [abs_of_nonneg (sub_nonneg.mpr g)] at ht ⊢
    have k : t-σ ∈ Icc 0 H := ⟨sub_nonneg.mpr g,ht⟩
    rw [P.after a₀ y h g,P.position_after a₀ y h k,P.evaluated a₀ y h k];rfl
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr g)] at ht ⊢
  have k : σ-t ∈ Icc 0 H := ⟨sub_nonneg.mpr g,ht⟩
  rw [P.before a₀ y h g,P.position_before a₀ y h k,P.evaluated a₀ y h k];rfl

end Scale

end
end CoulombR12.ClampedField
