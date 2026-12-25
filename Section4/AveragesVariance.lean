import CoulombR3.Section4.AveragesSafe
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}

variable [IsProbabilityMeasure ρ] [NeZero n] {E : Set PhasePoint}

def clip (R : ℝ) (x : State n) : State n := fun i => if ‖x i‖ ≤ R then x i else 0

lemma clip_meas (R : ℝ) (n : ℕ) : Measurable (clip (n:=n) R) :=
  Measurable.of_eval fun i => Measurable.ite (measurableSet_le (measurable_pi_apply i).norm
    measurable_const) (measurable_pi_apply i) measurable_const

lemma clip_bound (rp : 0 < R) (x : State n) (i : Fin n) : ‖clip R x i‖ ≤ R := by
  unfold clip
  split
  · assumption
  simpa using rp.le

theorem dispersion (v : confined ρ R) (rp : 0 < R) :
    variance (fun x : State n => assign x ρ) (copies ρ n) ≤ 64*R^4/n := by
  let f : State n → ℝ := fun x => assign (clip R x) ρ
  have a : (fun x : State n => assign x ρ) =ᵐ[copies ρ n] f := by
    filter_upwards [sample_ae (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v) n] with x hx
    have e : clip R x = x := funext fun i => ite_eq_left (hx i)
    unfold f
    rw [e]
  have m : Measurable f := (assign_cont v).measurable.comp (clip_meas _ _)
  have b (x) : |f x| ≤ 2*(R+R)^2 := by
    rw [abs_of_nonneg (assign_nn _ ρ)]
    exact assign_bound v (clip_bound rp _)
  rw [variance_congr a]
  refine (differences m b (d:=8*R^2/n) ?_).trans_eq ?_
  · intro i x y h
    exact one_site v (clip_bound rp x) i (fun j ne => by simp only [clip,h j ne])
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

def initialD (B : ExtendedBackground) (x : State n) :=
  w2 (empirical x) (phaseDensity (B.f 0))^2

lemma D_ae (B : ExtendedBackground) (n : ℕ) [NeZero n] :
    initialD B =ᵐ[TreeVolume.samples B (Fin n)] fun x => assign x (phaseDensity (B.f 0)) := by
  filter_upwards [safe_ae B n] with x hx
  exact empirical_eq (inj_safe hx) _

/-- Both estimates in (partition), for the actual squared Euclidean W₂. -/
theorem partition (B : ExtendedBackground) (n : ℕ) [NeZero n] :
    MemLp (initialD B) 2 (TreeVolume.samples B (Fin n)) ∧
    (∫ x, initialD B x ∂TreeVolume.samples B (Fin n)) ≤ 1632*B.C0^2*(n:ℝ)^(-(1/3:ℝ)) ∧
    variance (initialD B) (TreeVolume.samples B (Fin n)) ≤ 64*B.C0^4/n := by
  have m : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  have v := supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩
  have p := zero_lt_one.trans_le B.hC0
  rw [integral_congr_ae (D_ae B n),variance_congr (D_ae B n)]
  exact ⟨(assign_l2 v).ae_eq (D_ae B n).symm,expectation v p,dispersion v p⟩

end
end CoulombR3.Section4.Averages
