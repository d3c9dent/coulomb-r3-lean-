import CoulombR12.ConcentrationDetails.Six

/-! Extension from a measurable test interval to the deterministic prefix bounds by positivity, including the signed vector. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ConcentrationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {S : CharacteristicSample B n Ω} {j : Fin n} {g : PhasePoint → ℝ}

variable {Y U : ℝ → R3}

theorem raw_int (x : ContinuousOn X (Icc 0 s)) (v : ContinuousOn V (Icc 0 s))
    (y : ContinuousOn Y (Icc 0 s)) (u : ContinuousOn U (Icc 0 s))
    (rp : 0 < R) (m : ℕ) :
    IntegrableOn (fun t => (probeR X Y t ^ m)⁻¹)
      (probeSingleDomain X V Y U R s) volume := by
  have l := continuousOn_probeR x y
  have c : IsClosed (probeSingleDomain X V Y U R s) :=
    isClosed_Icc.isClosed_le ((continuousOn_probeD rp v u).div_const 2) l
  have sub : probeSingleDomain X V Y U R s ⊆ Icc 0 s := inter_subset_left
  have k := isCompact_Icc.of_isClosed_subset c sub
  have z : ∀ t ∈ probeSingleDomain X V Y U R s, probeR X Y t ^ m ≠ 0 :=
    fun t ht => pow_ne_zero _ ((half_pos (probeD_pos rp V U t)).trans_le ht.2).ne'
  exact (((l.mono sub).pow m).inv₀ z).integrableOn_compact k

theorem raw_le {J : Set ℝ} (x : ContinuousOn X (Icc 0 s)) (v : ContinuousOn V (Icc 0 s))
    (y : ContinuousOn Y (Icc 0 s)) (u : ContinuousOn U (Icc 0 s))
    (rp : 0 < R) (m : ℕ) (l : J ⊆ probeSingleDomain X V Y U R s) :
    |probeRawIntegral X Y J m| ≤
      probeRawIntegral X Y (probeSingleDomain X V Y U R s) m := by
  have a : ∀ t, 0 ≤ (probeR X Y t ^ m)⁻¹ :=
    fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg X Y t) _)
  unfold probeRawIntegral
  rw [abs_of_nonneg (integral_nonneg a)]
  exact setIntegral_mono_set (raw_int x v y u rp m)
    (Eventually.of_forall a) (Eventually.of_forall l)

theorem field_le {J : Set ℝ} (x : ContinuousOn X (Icc 0 s)) (v : ContinuousOn V (Icc 0 s))
    (y : ContinuousOn Y (Icc 0 s)) (u : ContinuousOn U (Icc 0 s))
    (rp : 0 < R) (l : J ⊆ Icc 0 s) :
    ‖probeFieldIntegral X V Y U R J‖ ≤
      probeRawIntegral X Y (probeSingleDomain X V Y U R s) 2 := by
  unfold probeFieldIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_coulombK]
  refine (le_abs_self _).trans (raw_le x v y u rp 2 ?_)
  exact fun t ht => ⟨l ht.1,(half_le_self (probeD_pos rp V U t).le).trans ht.2⟩

end
end CoulombR12.ConcentrationDetails
