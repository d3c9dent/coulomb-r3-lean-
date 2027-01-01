import CoulombR12.Marks.Volterra

/-! The near part of the pre-minimum impulse moment is bounded without
taking a logarithm. Use a²/r ≤ a(1 + a²/r²) with a² = 1/(NQ). -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}

theorem point (hn : 0 < N) (hq : 0 < Q) (hr : 0 < r) (hc : 0 < c)
    (h : c*Q*t ≤ r) :
    t * (N*r^2)⁻¹ ≤ radius N Q / c * (1 + Q⁻¹ * (N*r^2)⁻¹) := by
  have e := radius_sq hn hq
  have p : 0 < radius N Q := by unfold radius; positivity
  have s : radius N Q * r ≤ r^2 + radius N Q ^ 2 := by
    nlinarith [sq_nonneg (r-radius N Q)]
  have l : radius N Q ^ 2 / (r*c) ≤ radius N Q / c * (1 + radius N Q ^ 2/r^2) := by
    field_simp
    linarith
  have j : Q⁻¹ * (N*r^2)⁻¹ = radius N Q ^ 2/r^2 := by rw [e]; field_simp
  rw [j]
  refine le_trans ?_ l
  rw [e]
  field_simp
  linarith

theorem estimate {f r : ℝ → ℝ} {W : Set ℝ} (hu : s ≤ 1)
    (ht : τ ∈ Icc 0 s) (ca : ContinuousOn f (Icc 0 s))
    (nn : ∀ t ∈ Icc 0 s, 0 ≤ f t) (hm : MeasurableSet W)
    (cc : ContinuousOn r (Icc 0 s)) (rn : ∀ t ∈ Icc 0 s, 0 ≤ r t)
    (main : ∀ t ∈ Icc 0 s ∩ W, (τ-t)*f t ≤ r t) :
    weighted f τ ≤ (∫ t in Icc 0 s, r t) + (∫ t in Icc 0 s \ W, f t) := by
  have sub : Icc 0 τ ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have ct : IntegrableOn (fun t => (τ-t)*f t) (Icc 0 τ) :=
    (((continuousOn_const.sub continuousOn_id).mul ca).integrableOn_Icc).mono_set sub
  rw [weighted,← integral_inter_add_sdiff hm ct]
  apply add_le_add
  · have sub' := (inter_subset_left (t:=W)).trans sub
    refine (setIntegral_mono_on (ct.mono_set inter_subset_left) (cc.integrableOn_Icc.mono_set sub')
      (measurableSet_Icc.inter hm) (fun t h => main t ⟨sub h.1,h.2⟩)).trans ?_
    exact setIntegral_mono_set cc.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall rn)) sub'.eventuallySubset
  · have sub' : Icc 0 τ \ W ⊆ Icc 0 s \ W := fun _ h => ⟨sub h.1,h.2⟩
    have g := (ca.integrableOn_Icc (μ := volume)).mono_set (show Icc 0 s \ W ⊆ Icc 0 s from sdiff_subset)
    refine (setIntegral_mono_on (ct.mono_set sdiff_subset) (g.mono_set sub')
      (measurableSet_Icc.diff hm) (fun t h => mul_le_of_le_one_left (nn t (sub h.1))
        (by linarith [h.1.1,ht.2]))).trans ?_
    exact setIntegral_mono_set g ((ae_restrict_iff' (measurableSet_Icc.diff hm)).mpr
      (Eventually.of_forall fun t h => nn t h.1)) sub'.eventuallySubset
end Passages.Marks
end
end CoulombR12
