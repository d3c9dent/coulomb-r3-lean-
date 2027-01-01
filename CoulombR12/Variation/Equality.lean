import CoulombR12.Variation.Flight

/-! Equality at all times in a null Jacobi flight and strict nonfocusing. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

namespace Flight
variable (F : Flight P f u j a b)
include F

theorem equality (hb : b ≤ S) (sT : S ≤ T) (q : ∀ v, Trial v S → r * kinetic v S ≤ action P v S)
    (hr : 0 ≤ r) (k : f b = 0) (ht : t ∈ Icc a b) :
    integrand P r f u t = ‖u t‖^2 + ⟪f t,j t⟫ := by
  have g (s) (hs : s ∈ Icc a b) : integrand P r f u s ≤ ‖u s‖^2 + ⟪f s,j s⟫ := by
    rw [integrand]
    linarith only [F.key hs,mul_nonneg hr (sq_nonneg ‖u s‖)]
  apply (g _ ht).eq_of_not_lt
  intro h
  have d : ContinuousOn (integrand P r f u) (Icc a b) :=
    (continuousOn_const.mul (F.cu.norm.pow 2)).add (along P continuousOn_id F.cf
      (Icc_subset_Icc F.ha F.hb))
  have c : ContinuousOn (fun s => ‖u s‖^2 + ⟪f s,j s⟫) (Icc a b) :=
    (F.cu.norm.pow 2).add (F.cf.inner F.cj)
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt F.lt
    d c (fun _ hs => g _ (Ioc_subset_Icc_self hs)) ⟨t,ht,h⟩
  rw [F.total,k,inner_zero_left] at e
  exact e.not_ge (F.arc.extend F.ha hb sT F.start k q)

theorem attains (hb : b ≤ S) (sT : S ≤ T) (h : Nonnegative P S) (k : f b = 0)
    (ht : t ∈ Icc a b) : m P t (f t) = ⟪f t,j t⟫ := by
  simpa [integrand] using F.equality hb sT (r:=0) (fun _ e => by simpa using h _ e)
    le_rfl k ht

theorem strict (hb : b ≤ S) (sT : S ≤ T) (h : 0 < constant P S) (k : f b = 0) :
    u a = 0 := by
  have na := F.ha.trans (F.lt.le.trans hb)
  have ht := left_mem_Icc.mpr F.lt.le
  have u₀ := F.equality hb sT (fun _ e => inequality P na sT e) h.le k ht
  have e : constant P S * ‖u a‖^2 = 0 := by
    simp only [integrand,F.start,m_zero,inner_zero_left] at u₀
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left h.ne'))

end Flight

end
end CoulombR12.Variation
