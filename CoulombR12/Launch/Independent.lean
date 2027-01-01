import CoulombR12.Launch.Weighted

/-! Uniform independent-parent event under the original product law.
The exceptional phase set is removed once for all labels and targets. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move

open CoulombR3.Section4.Main (iid)
open CoulombR3.Section2.Particles

def someLabel (B : Set PhasePoint) (N : ℕ) : Set (State N) :=
  ⋃ i : Fin N, (eval i) ⁻¹' B

lemma someLabel_meas {B : Set PhasePoint} (h : MeasurableSet B) (N : ℕ) :
    MeasurableSet (someLabel B N) :=
  MeasurableSet.iUnion fun i => h.preimage (measurable_pi_apply i)

lemma one_label (P : Density T) (tn : 0 ≤ T) {B : Set PhasePoint}
    (h : MeasurableSet B) (f : volume B ≠ ⊤) :
    (phaseDensity (P.f 0)).real B ≤ P.cf * volume.real B := by
  have hf : phaseDensity (P.f 0) B ≤ ENNReal.ofReal P.cf * volume B := by
    rw [phaseDensity,withDensity_apply _ h]
    refine le_trans (b:=∫⁻ _z in B, ENNReal.ofReal P.cf)
      (setLIntegral_mono' h fun z _ =>
        ENNReal.ofReal_le_ofReal (P.bounded 0 (left_mem_Icc.mpr tn) z)) ?_
    rw [setLIntegral_const]
  have v := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f) hf
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal P.hcf.le] at v
  exact v

lemma someLabel_cost (P : Density T) (tn : 0 ≤ T) {B : Set PhasePoint}
    (h : MeasurableSet B) (f : volume B ≠ ⊤) (N : ℕ) :
    (iid (P.f 0) N).real (someLabel B N) ≤ N * (P.cf * volume.real B) := by
  let := P.prob
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have step (i : Fin N) : (iid (P.f 0) N).real (eval i ⁻¹' B) ≤ P.cf * volume.real B := by
    have e := (measurePreserving_eval (fun _ : Fin N => phaseDensity (P.f 0)) i).measureReal_preimage
      h.nullMeasurableSet
    exact e.trans_le (one_label P tn h f)
  exact (Finset.sum_le_sum fun i _ => step i).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

lemma iid_scale (A C : ℝ) (ap : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) * (C * (A * fine N)^(2.03:ℝ)) ≤ (N:ℝ)^(-(0.01:ℝ)) := by
  filter_upwards [Subpower.const (C*A^(2.03:ℝ)) 0.00297 (by norm_num),eventually_gt_atTop 0]
    with N m h
  have np : 0 < (N:ℝ) := by exact_mod_cast h
  have u := Real.rpow_pos_of_pos np (-(0.499:ℝ))
  rw [fine,Real.mul_rpow ap.le u.le,←Real.rpow_mul np.le,←mul_assoc C]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (by positivity)) np.le).trans_eq
  rw [←Real.rpow_add np,mul_comm,←Real.rpow_add_one np.ne']
  norm_num

theorem independent (tn : 0 ≤ T) (ln : 0 ≤ L) (dn : 0 ≤ D)
    (dp : 0 < d) (h : returnCondition W P) (S : Threshold W μ) (n : ℕ) (ap : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ K : Set PhasePoint, Range K L → (∀ z ∈ K, S.s N/2 ≤ W.Γ z) →
      ∃ B : Set (State N), MeasurableSet B ∧ (iid (P.f 0) N).real B ≤ (N:ℝ)^(-(0.01:ℝ)) ∧
        ∀ x ∉ B, ∀ i, ‖x i‖ ≤ L →
          test P K L d D n (A*fine N) (ordinary P (x i)) T < tolerance N := by
  obtain ⟨C,_,g⟩ := weighted tn ln dn dp h S n
  filter_upwards [g,bin_scale A,iid_scale A (P.cf*C) ap,eventually_gt_atTop 0]
    with N b c q i K k f
  have np : 0 < (N:ℝ) := by exact_mod_cast i
  have u : A*fine N ≤ (N:ℝ)^(-(0.000004:ℝ)) := by
    simpa [fine] using c 0 (by norm_num)
  obtain ⟨E,m,v,z,w⟩ := b K k f _ (mul_pos ap (Real.rpow_pos_of_pos np _)) u
  refine ⟨someLabel E N,someLabel_meas m _,?_,fun x hx j y => w _ y
    (fun e => hx (mem_iUnion.mpr ⟨j,e⟩))⟩
  refine (someLabel_cost P tn m v N).trans (le_trans ?_ q)
  rw [mul_assoc P.cf]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z P.hcf.le) np.le

end LaunchTest
end
end CoulombR12
