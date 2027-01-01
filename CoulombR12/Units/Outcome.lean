import CoulombR12.Units.Evolution

/-! Comparison of physical observables under changes of units. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open CoulombR3.Section4.Quadratic CoulombR3.Section4.Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : Density T} {Q : Density S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
open CoulombR3.Section4.Units (Clock entry array array_cancel array_safe array_undo dist_scale empirical_law eventually_large frame gap_m gap_up iid independent_law jw_image ke_scale kin_scale largeEnough lower lower_pos mse_up pe_scale phase_embed phase_norm pot_scale reverse_law runs stretch stretch_pos tv_exact w_image)

lemma observed_up (v : F.Valid12 P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    (frame F h).observed (array b n x) t ≤ stretch b * F.observed x (b^3*t) := by
  unfold Evolution.observed
  rw [← (empirical_law h.pos x ht.1).map_eq,← (frame_law v h ht).map_eq]
  exact w_image h.pos _ _

lemma observed_down (v : F.Valid12 P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    F.observed x (b^3*t) ≤ stretch b⁻¹ * (frame F h).observed (array b n x) t := by
  unfold Evolution.observed
  rw [← (reverse_law h.pos (empirical_law h.pos x ht.1)).map_eq,
    ← (reverse_law h.pos (frame_law v h ht)).map_eq]
  exact w_image (inv_pos.mpr h.pos) _ _

lemma kinetic_scale (v : F.Valid12 P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    (frame F h).kinetic t = b^2 * F.kinetic (b^3*t) := by
  unfold kinetic
  rw [← (frame_law v h ht).integral_comp (phase_embed h.pos) CoulombR3.Section4.Energy.ke]
  simp_rw [ke_scale h.pos,integral_const_mul]

lemma potential_scale (v : F.Valid12 P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    (frame F h).potential t = b^2 * F.potential (b^3*t) := by
  have := law_prob v (h.mem ht)
  have m := frame_law v h ht
  have i := (m.prod m).integral_comp ((phase_embed h.pos).prodMap (phase_embed h.pos))
    (fun z => CoulombR3.Section4.Energy.pe z.1 z.2)
  simp only [Prod.map_fst,Prod.map_snd,pe_scale,integral_const_mul] at i
  rw [potential,potential,← i]
  ring

lemma errors_scale (v : F.Valid12 P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    (frame F h).errors (array b n x) t = b^2 * F.errors x (b^3*t) := by
  unfold errors
  rw [runs h.pos x ht.1,kin_scale h.pos,pot_scale,kinetic_scale v h ht,potential_scale v h ht]
  simp only [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg b),mul_add]

lemma particle_law (v : F.Valid12 P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b n) (CoulombR3.Section4.Marginal.evolve (F.ensemble n) (b^3*t))
      (CoulombR3.Section4.Marginal.evolve ((frame F h).ensemble n) t) := by
  have m := (array b n).continuous.measurable
  refine ⟨m,?_⟩
  rw [CoulombR3.Section4.Marginal.evolve,CoulombR3.Section4.Marginal.evolve,← (array_law v h n).map_eq,
    Measure.map_map m (run_meas np (h.mem ht).1),Measure.map_map (run_meas np ht.1) m]
  exact congrArg (fun f => (F.ensemble n).map f) (funext fun x => (runs h.pos x ht.1).symm)

lemma joint_law (v : F.Valid12 P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b k) (CoulombR3.Section4.Marginal.trueLaw (F.law 0) kn (b^3*t))
      (CoulombR3.Section4.Marginal.trueLaw ((frame F h).law 0) kn t) := by
  have p := particle_law v h np ht
  have m := (array b k).continuous.measurable
  refine ⟨m,?_⟩
  change Measure.map (array b k) (Measure.map (CoulombR3.Section4.Marginal.first kn)
      (CoulombR3.Section4.Marginal.evolve (F.ensemble n) (b^3*t))) =
    Measure.map (CoulombR3.Section4.Marginal.first kn) (CoulombR3.Section4.Marginal.evolve ((frame F h).ensemble n) t)
  rw [← p.map_eq,Measure.map_map m (CoulombR3.Section4.Marginal.first_m kn),
    Measure.map_map (CoulombR3.Section4.Marginal.first_m kn) p.measurable]
  rfl

lemma iid_law (v : F.Valid12 P) (h : Clock b T S) (k : ℕ) (ht : t ∈ Icc 0 S) :
    MeasurePreserving (array b k) (copies (F.law (b^3*t)) k) (copies ((frame F h).law t) k) := by
  have m := frame_law v h ht
  have p := law_prob v (h.mem ht)
  have q : IsProbabilityMeasure ((frame F h).law t) := by
    rw [← m.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr p
  exact iid k m

lemma joint_up (v : F.Valid12 P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    (frame F h).jointDist kn t ≤ stretch b * F.jointDist kn (b^3*t) := by
  unfold jointDist
  rw [← (joint_law v h np kn ht).map_eq,← (iid_law v h k ht).map_eq]
  exact jw_image h.pos _ _

lemma distance_eq (v : F.Valid12 P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (kn : k ≤ n) (ht : t ∈ Icc 0 S) :
    (frame F h).distance kn t = F.distance kn (b^3*t) := by
  have := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have := law_prob v (h.mem ht)
  have := CoulombR3.Section4.Marginal.evolve_prob (M:=F.ensemble n) np (h.mem ht).1
  have p : IsProbabilityMeasure (CoulombR3.Section4.Marginal.trueLaw (F.law 0) kn (b^3*t)) :=
    CoulombR3.Section4.Marginal.marginal_prob kn
  unfold distance
  rw [← (joint_law v h np kn ht).map_eq,← (iid_law v h k ht).map_eq]
  exact tv_exact h.pos _ _

theorem fixed (v : F.Valid12 P) (h : Clock b T S) (w : F.Fixed k) :
    (frame F h).Fixed k := by
  have u := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have m := initial_law v h
  have z : IsProbabilityMeasure ((frame F h).law 0) := by
    rw [← m.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr u
  have sp := stretch_pos h.pos
  refine ⟨fun kn => independent_law kn,?_,?_⟩
  · intro δ dp ε ep
    filter_upwards [w.paths _ (div_pos dp sp) _ ep] with n e kn
    have a : MeasurableSet {x | δ ≤ (frame F h).gap kn x} :=
      measurableSet_le measurable_const (gap_m _ _)
    rw [← (array_law v h n).measureReal_preimage a.nullMeasurableSet]
    refine (measureReal_mono ?_).trans_lt (e kn)
    intro x hx
    exact (div_le_iff₀' sp).mpr ((show δ ≤ (frame F h).gap kn (array b n x) from hx).trans
      (gap_up _ h kn x))
  · intro δ dp
    filter_upwards [w.joint _ (div_pos dp sp),eventually_gt_atTop (0:ℕ)] with n e np kn t ht
    exact (joint_up v h (by exact_mod_cast np) kn ht).trans_lt
      ((lt_div_iff₀' sp).mp (e kn _ (h.mem ht)))

lemma good (v : F.Valid12 P) (h : Clock b T S) (x : State n)
    (p : F.Good ε c C x) (g : largeEnough b ε η n) (u : stretch b*C ≤ L) :
    (frame F h).Good η (lower b c) L (array b n x) := by
  have sp := stretch_pos h.pos
  refine ⟨array_safe h.pos p.init,(mse_up F h x).trans
    ((mul_le_mul_of_nonneg_left p.mean (sq_nonneg _)).trans g.1),?_,?_,?_,?_⟩
  · intro t ht i
    rw [runs h.pos _ ht.1,entry]
    exact (phase_norm h.pos _).trans ((mul_le_mul_of_nonneg_left
      (p.phase _ (h.mem ht) i) sp.le).trans u)
  · intro t ht i j ne
    rw [runs h.pos _ ht.1,dist_scale]
    refine (div_le_div_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p.apart _ (h.mem ht) i j ne) (by positivity)
  · intro t ht
    obtain ⟨a,d⟩ := p.wasserstein _ (h.mem ht)
    have r : 0 ≤ (n:ℝ)^(-(1/6:ℝ)) := by positivity
    constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_right ..) r).trans ?_
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀' (stretch_pos (inv_pos.mpr h.pos))).mpr
        (a.trans (observed_down v h x ht))
    · refine (observed_up v h x ht).trans ((mul_le_mul_of_nonneg_left d sp.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right u r
  · intro t ht
    rw [errors_scale v h x ht]
    exact (mul_le_mul_of_nonneg_left (p.energy _ (h.mem ht)) (sq_nonneg _)).trans g.2

lemma tv_rate (v : F.Valid12 P) (h : Clock b T S) (p : F.TotalVariation ε C d)
    (cp : 0 ≤ C) (cl : C ≤ L) (el : ε ≤ η) :
    (frame F h).TotalVariation η L d := by
  intro n k kp kn t ht
  rw [distance_eq v h (by exact_mod_cast kp.trans_le kn) kn ht]
  exact tv_mono p cp cl le_rfl el kp kn _ (h.mem ht)

lemma pull_array (v : F.Valid12 P) (h : Clock b T S) (n : ℕ) :
    MeasurePreserving (array b⁻¹ n) ((frame F h).ensemble n) (F.ensemble n) := by
  have m := (array b⁻¹ n).continuous.measurable
  have a := array_law v h n
  refine ⟨m,?_⟩
  rw [← a.map_eq,Measure.map_map m a.measurable,
    show ⇑(array b⁻¹ n) ∘ array b n = id from funext (array_cancel h.pos),Measure.map_id]

theorem rates (v : F.Valid12 P) (h : Clock b T S) (l : ε < η) (p : F.Outcome ε) :
    ∃ c L d : ℝ, 0 < c ∧ 0 < L ∧ 0 < d ∧
      (frame F h).Success η c L d ∧ (frame F h).TotalVariation η L d := by
  obtain ⟨c,C,d,cp,Cp,dp,s,tv⟩ := p.rates
  obtain ⟨D,_,r⟩ := CoulombR3.Section4.Energy.finite_prefix (eventually_large b l) dp
  let L := max C (max D (stretch b*C))
  have cl : C ≤ L := le_max_left ..
  have dl : D ≤ L := le_max_of_le_right (le_max_left ..)
  have sl : stretch b*C ≤ L := le_max_of_le_right (le_max_right ..)
  refine ⟨lower b c,L,d,lower_pos h.pos cp,Cp.trans_le cl,dp,?_,tv_rate v h tv Cp.le cl l.le⟩
  intro n np
  rcases r n np with g|e
  · obtain ⟨E,m,a,w⟩ := s n np
    have j := pull_array v h n
    refine ⟨_,j.measurable m,?_,?_⟩
    · rw [j.measureReal_preimage m.nullMeasurableSet]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right cl (by positivity)) 1).trans a
    · intro y hy
      have f := good v h _ (w (array b⁻¹ n y) hy) g sl
      rwa [array_undo h.pos] at f
  · refine ⟨∅,MeasurableSet.empty,?_,fun _ a => a.elim⟩
    rw [measureReal_empty]
    exact sub_nonpos.mpr (e.trans (mul_le_mul_of_nonneg_right dl (by positivity)))

end
end CoulombR12.Units
