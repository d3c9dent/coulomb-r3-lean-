import CoulombR12.Dependence.Near

/-! A C¹ comparison estimate without differentiation of a second-order transport equation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma Prefix.along_lip (q : Prefix P Q θ t) (hs : s ∈ Icc 0 t) (z w : PhasePoint) :
    ‖along P Q t z s - along P Q t w s‖ ≤ (2*P.cf*growth P*‖z-w‖)*θ s := by
  have a := (q.close _ hs).difference (q.sub hs) (q.inside hs)
    (Q.move t s z) (Q.move t s w)
  have e : 0 ≤ θ s := (norm_nonneg _).trans ((q.close _ hs).value 0)
  have j := P.hcf
  exact a.trans ((mul_le_mul_of_nonneg_left (q.lip hs z w) (by positivity)).trans_eq (by ring))

theorem Prefix.first (q : Prefix P Q θ t) (c : Continuous θ) (h : Near (P.f 0) (Q.f 0) δ) :
    Near (P.f t) (Q.f t) (estimate P δ (cost θ t)) := by
  refine ⟨q.value c h,?_⟩
  intro z w
  have u := int P Q q.le q.time z
  have v := int P Q q.le q.time w
  rw [duhamel P Q q.le q.time z,duhamel P Q q.le q.time w,sub_sub_sub_comm,
    ← intervalIntegral.integral_sub u v]
  have i := h.lip (Q.move t 0 z) (Q.move t 0 w)
  have j := i.trans (mul_le_mul_of_nonneg_left
    (q.lip (left_mem_Icc.mpr q.time.1) z w) h.nonnegative)
  have k := norm_int q.time.1 c (u.sub v) (C:=2*P.cf*growth P*‖z-w‖)
    (fun s hs => q.along_lip hs z w)
  refine (norm_sub_le ..).trans ((add_le_add j k).trans_eq ?_)
  unfold estimate
  ring

end
end CoulombR12.Dependence
