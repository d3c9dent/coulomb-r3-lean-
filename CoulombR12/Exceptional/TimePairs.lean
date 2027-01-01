import CoulombR12.Returns.Dated

/-! If a measurable time set has mass r, it has ≳ r² ordered pairs at
separations at least c r and at most a prescribed positive constant.
The constants depend only on T and the upper separation. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

abbrev Dates := ℝ × ℝ

def separated (U : Set ℝ) (δ L : ℝ) : Set Dates :=
  (U ×ˢ U) ∩ {e | |e.2-e.1| ∈ Icc δ L}

lemma separated_meas {U : Set ℝ} (m : MeasurableSet U) (δ L : ℝ) :
    MeasurableSet (separated U δ L) :=
  (m.prod m).inter (measurableSet_Icc.preimage (measurable_snd.sub measurable_fst).abs)

lemma time_cover (T : ℝ) (l : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set ℝ, ∀ r : ℝ, 0 < r → r ≤ (times T).real U →
      ∃ a : ℝ, r/C ≤ (times T).real (U ∩ ball a (L/2)) := by
  let J (a : ℝ) := ball a (L/2)
  have m : Icc 0 T ⊆ ⋃ a, J a := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos l)⟩
  obtain ⟨S,h⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_ball) m
  let C : ℝ := S.card+1
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro U r rp rr
  have v : (times T).real U ≤ (times T).real (⋃ a ∈ S, U ∩ J a) := by
    have e : U ∩ Icc 0 T ⊆ ⋃ a ∈ S, U ∩ J a := by
      rintro x ⟨hx,ht⟩
      obtain ⟨a,b⟩ := mem_iUnion.mp (h ht)
      obtain ⟨ha,y⟩ := mem_iUnion.mp b
      exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hx,y⟩⟩
    have eq : (times T).real U = (times T).real (U ∩ Icc 0 T) := by
      unfold times Measure.real
      rw [Measure.restrict_apply' measurableSet_Icc,Measure.restrict_apply' measurableSet_Icc,
        inter_assoc,inter_self]
    rw [eq]
    exact measureReal_mono e (measure_ne_top _ _)
  by_contra! a
  have b := (rr.trans v).trans (measureReal_biUnion_finset_le S (fun x => U ∩ J x))
  have f : r ≤ ∑ _x ∈ S, r/C := b.trans (Finset.sum_le_sum fun x _ => (a x).le)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ cp] at f
  unfold C at f
  nlinarith

lemma time_ball (T a : ℝ) (d : 0 ≤ δ) : (times T).real (ball a δ) ≤ 2*δ := by
  rw [← Real.volume_real_ball (a:=a) d]
  exact ENNReal.toReal_mono (measure_ball_lt_top ..).ne (Measure.restrict_le_self _)

lemma separated_lower (T : ℝ) (l : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set ℝ, MeasurableSet U → ∀ r : ℝ,
      0 < r → r ≤ (times T).real U →
      (c*r)^2 ≤ ((times T).prod (times T)).real (separated U (c*r) L) := by
  obtain ⟨C,cp,g⟩ := time_cover T l
  let c := 1/(4*C)
  have p : 0 < c := by unfold c; positivity
  refine ⟨c,p,?_⟩
  intro U m r rp rr
  obtain ⟨a,b⟩ := g U r rp rr
  let A := U ∩ ball a (L/2)
  let E := separated U (c*r) L
  have e : r/C = 4*(c*r) := by unfold c; field_simp
  have cr : 0 < c*r := mul_pos p rp
  rw [e] at b
  have low : ∀ x ∈ A, c*r ≤ fibre (times T) E x := by
    rintro x ⟨hx,hx'⟩
    have s : A ⊆ (Prod.mk x ⁻¹' E) ∪ ball x (c*r) := by
      rintro y ⟨hy,hy'⟩
      by_cases q : y ∈ ball x (c*r)
      · exact Or.inr q
      have low : c*r ≤ dist y x := le_of_not_gt q
      have up : dist y x ≤ L := by
        rw [mem_ball] at hx' hy'
        linarith [dist_triangle_right y x a]
      exact Or.inl ⟨⟨hx,hy⟩,by rw [Real.dist_eq] at low up; exact ⟨low,up⟩⟩
    have u := (b.trans (measureReal_mono s)).trans (measureReal_union_le ..)
    unfold fibre
    linarith [time_ball T x cr.le]
  have w := (occupancy_cost (ν:=times T) (ν₀:=times T) (separated_meas m (c*r) L)
    (measure_ne_top _ _) cr low).2
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (show c*r ≤ (times T).real A by
    exact (show c*r ≤ 4*(c*r) by linarith).trans b) cr.le).trans w

end Exceptional
end
end CoulombR12
