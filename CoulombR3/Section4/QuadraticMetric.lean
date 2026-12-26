import CoulombR3.Section4.QuadraticMoving
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


/-- Squared Euclidean distance in phase space. Lean uses the maximum norm
on the direct product, so the two three-dimensional costs are added explicitly. -/
def sq (x y : PhasePoint) : ℝ := ‖x.1-y.1‖^2+‖x.2-y.2‖^2

def w2 (μ ν : Measure PhasePoint) := Real.sqrt (infCost sq μ ν)

def jointSq (x y : State k) : ℝ := ∑ i, sq (x i) (y i)

def jointW2 (μ ν : Measure (State k)) := Real.sqrt (infCost jointSq μ ν)

def empirical (x : State n) := (uniform n).map x

def assign (x : State n) (ρ : Measure PhasePoint) :=
  infCost (fun i => sq (x i)) (uniform n) ρ

lemma sq_nn (z w : PhasePoint) : 0 ≤ sq z w := by unfold sq; positivity

lemma jointSq_nn (x y : State n) : 0 ≤ jointSq x y := Finset.sum_nonneg fun _ _ => sq_nn ..

lemma sq_lower (z w : PhasePoint) : ‖z-w‖^2 ≤ sq z w := by
  change (max ‖z.1-w.1‖ ‖z.2-w.2‖)^2 ≤ _
  unfold sq
  rcases le_total ‖z.1-w.1‖ ‖z.2-w.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma sq_upper (z w : PhasePoint) : sq z w ≤ 2*‖z-w‖^2 := by
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (z-w)) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (z-w)) _)

lemma sq_add (x y z : PhasePoint) : sq x z ≤ 2*(sq x y + sq y z) := by
  have e (a b c : R3) : ‖a-c‖^2 ≤ 2*(‖a-b‖^2+‖b-c‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) 2).trans
    nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]
  unfold sq
  linarith [e x.1 y.1 z.1,e x.2 y.2 z.2]

lemma sq_meas : Measurable (uncurry sq) := by unfold uncurry sq; fun_prop

lemma w2_sq (μ ν : Measure PhasePoint) : w2 μ ν ^ 2 = infCost sq μ ν :=
  Real.sq_sqrt (infCost_nn sq_nn μ ν)

lemma assign_nn (x : State n) (ρ : Measure PhasePoint) : 0 ≤ assign x ρ :=
  infCost_nn (fun _ => sq_nn _) _ _

lemma inj_safe (h : x ∈ safe 0) : Injective x := by
  intro i j e
  by_contra a
  simpa [diff,e] using h i j a

theorem empirical_eq [NeZero n] (hx : Injective x) (ρ : Measure PhasePoint) :
    w2 (empirical x) ρ ^ 2 = assign x ρ := by
  let e := (measurable_of_finite x).measurableEmbedding hx
  rw [w2_sq]
  have h := costs_map (uniform n) ρ (measurable_of_finite x) measurable_id
    e.measurable_invFun measurable_id e.leftInverse_invFun (fun _ => rfl) sq_meas
  rw [Measure.map_id] at h
  exact congrArg sInf h

theorem empirical_flow_eq [NeZero n] (hx : Injective x) (ht : t ∈ Icc 0 B.T) :
    w2 (empirical x) (phaseDensity (B.f t)) ^ 2 =
      infCost (fun i z => sq (x i) (B.Φ t z)) (uniform n) (phaseDensity (B.f 0)) := by
  let e := (measurable_of_finite x).measurableEmbedding hx
  have h : LeftInverse (B.Ψ t 0) (B.Φ t) := by
    intro z
    rw [←B.hΨ_zero _ ht, B.hΨ_comp _ ⟨(neg_nonpos.mpr B.hTbar.le).trans ht.1,ht.2⟩ _
      ⟨neg_nonpos.mpr B.hTbar.le,B.hT.le⟩,B.hΨ_self]
  rw [w2_sq,← B.hΦ_transport t ht]
  exact congrArg sInf (costs_map _ _ (measurable_of_finite x) (B.hΦ_meas t)
    e.measurable_invFun (B.hΨ_meas t 0) e.leftInverse_invFun h sq_meas)

end
end CoulombR3.Section4.Quadratic
