import CoulombR3.Section2.MixedJoined
import CoulombR12.Hard.Physical

/-! Width without a global radial hypothesis. The extended radius agrees
at each time in the integration interval. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

set_option maxHeartbeats 2200000 in
theorem mixed_width_physical {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P Q : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {β A₀ K : ℝ} (hN3 : 3 ≤ N) (hA : 0 < A₀) (hk : 0 ≤ K)
    {G : SimpleGraph (Fin N)}
    (hg : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (e : LocalEdge P) (f : LocalEdge Q) (F : Profile Q f.left f.right)
    (heq : Q.N = P.N) (ht : Q.t₁ ≤ B.T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ min P.t₁ Q.t₁)
    (main : ∀ t ∈ Icc a b, |t-F.tau| ≤ F.lag) :
    let H := bulkTraceConst B β
    let L := A₀ * Real.log P.N
    let D := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let w := Q.totalWeight f.left f.right B.T A₀
    let v := P.totalWeight e.left e.right B.T A₀
    (∫ t in a..b, (1 + |t-F.tau| / F.h) *
        secantKernel K P.N (Repeat.radius f t) (Repeat.radius e t)) ≤
      K * (H+1) / F.c * (1 + 2 * Real.log (1 + F.Q * Q.t₁ / F.p) / F.c) *
        Real.sqrt (L/D) * Real.sqrt (w * (L*v)) := by
  intro H L D w v
  have hn : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hn' : 3 ≤ Q.N := heq.symm ▸ hn
  have hN := P.hN
  have hl : 0 < L := mul_pos hA (log_pos_of_three_le hn)
  have hh : 0 < H := bulkTraceConst_pos _ _
  have hfq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hd : 0 < D := lt_min (by positivity [F.hC]) (by positivity [F.hC,F.qFactor_pos])
  have hs : b ≤ P.t₁ := hb.trans (min_le_left ..)
  have hq : b ≤ Q.t₁ := hb.trans (min_le_right ..)
  have hr := regular e hP.2.2.1 hs
  have hr' := regular f F.h0 hq
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hv : 0 ≤ v := by
    have ht' : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
    unfold v
    rw [← P.pulseWeightMeasure_real_univ e.left e.right hP.2.2.1 e.property.2
      (regular e hP.2.2.1 le_rfl).pos B.hT B.hT hA hn ht']
    exact measureReal_nonneg
  have hw : 0 ≤ w := by
    unfold w
    rw [← Q.pulseWeightMeasure_real_univ f.left f.right F.h0 F.hsim F.hsep B.hT B.hT hA hn' ht]
    exact measureReal_nonneg
  let r₁ := fun t => max (F.c * (F.p + F.Q * |t-F.tau|)) (Repeat.radius f t)
  have ct : ContinuousOn r₁ (Icc 0 Q.t₁) :=
    (show Continuous (fun t => F.c * (F.p + F.Q * |t-F.tau|)) by fun_prop).continuousOn.sup F.r_cont
  have lo (t : ℝ) (_ht : t ∈ Icc 0 Q.t₁) : F.c * (F.p + F.Q * |t-F.tau|) ≤ r₁ t :=
    le_max_left ..
  refine lemma_2_3_mixedpulse_width (r := r₁) (r' := Repeat.radius e)
    (k := fun t => secantKernel K P.N (Repeat.radius f t) (Repeat.radius e t)) hN F.p_pos F.hQ F.hQ1 F.hc
    F.htau ⟨ha,hab.trans hq⟩ ⟨ha.trans hab,hq⟩ hab hk (by positivity) (by positivity)
    hw (mul_nonneg hl.le hv) ct lo (hr.cont.mono hsub)
    (fun t h => hr.pos t (hsub h)) (((continuous hN hr' hr K).mono hsub).intervalIntegrable_of_Icc hab)
    ?_ ?_ ?_ ?_
  · intro t h
    have := hr.pos t (hsub h)
    have := hr'.pos t (hsub h)
    rw [show r₁ t = Repeat.radius f t from max_eq_right (F.near t ⟨ha.trans h.1,h.2.trans hq⟩ (main t h))]
    unfold secantKernel
    field_simp
    exact le_of_eq (by ring)
  · intro t h
    have hu := inverse_radius_of_bulk hP hN3 hA hg e.property.2.2
      (show t ∈ Icc 0 P.t₁ from ⟨ha.trans h.1,h.2.trans hs⟩)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine hu.trans ?_
    change H * A₀ * P.N * Real.log P.N * v ≤ _
    rw [show H * A₀ * P.N * Real.log P.N * v = H * (P.N * (L*v)) by unfold L; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have hu := (localPair_trace_of_bulk hP hN3 hA hg e.property.2.2
      (show P.t₁ ∈ Icc 0 P.t₁ from ⟨(ha.trans hab).trans hs,le_rfl⟩)).2
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    have hi : ContinuousOn (fun t => (P.N*Repeat.radius e t^2)⁻¹) (Icc 0 b) :=
      (continuousOn_const.mul (hr.cont.pow 2)).inv₀ fun t h =>
        (mul_pos hN (pow_pos (hr.pos t h) 2)).ne'
    refine (setIntegral_mono_set (hi.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
        (fun t h => by positivity [hr.pos t h]))) (Eventually.of_forall hsub)).trans
      ((impulse_le e hP.2.2.1 hs).trans (hu.trans ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have h := F.totalWeight_lower B.hT hA hn' ht
    unfold Profile.Wscale pulseAmp at h
    rw [heq,one_div] at h
    change L⁻¹ * (D * (P.N * F.p^2 * F.Q^2)⁻¹) ≤ w at h
    rw [← div_eq_inv_mul,div_le_iff₀ hl] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ D,mul_comm L]
    exact h

end Passages.Mixed
end
end CoulombR12
