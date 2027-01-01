import CoulombR12.Classical.Comparison

/-! Obtaining the uniform regularity of a compact classical solution from
the initial C¹,¹ bound. Only the first derivatives of the comparison
solution occur in the hypotheses. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable {T S t ε : ℝ} {f₀ : PhasePoint → ℝ}

namespace C11
open Box

/-- Restriction of the comparison class does not require a regularity upgrade. -/
def restrictFirst (Q : Tower.First T) (h : S ≤ T) : Tower.First S where
  f := Q.f
  fc := Q.fc.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  df := Q.df
  derivative t ht := Q.derivative t ⟨ht.1,ht.2.trans_le h⟩
  vlasov t ht := Q.vlasov t ⟨ht.1,ht.2.trans_le h⟩
  phaseD := Q.phaseD
  phaseDeriv t ht := Q.phaseDeriv t (Icc_subset_Icc_right h ht)
  phaseC := Q.phaseC.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  compact := by
    obtain ⟨r,b⟩ := Q.compact
    exact ⟨r,fun t ht => b t (Icc_subset_Icc_right h ht)⟩

lemma restart_seed (Q : Tower.First T) (ht : t ∈ Icc 0 T) :
    Seed (Q.f t) (4*Q.c₀) (2*max 1 Q.cf) := by
  have c := Q.hc₀
  have d := le_max_right (1:ℝ) Q.cf
  have m := le_max_left (1:ℝ) Q.cf
  refine ⟨by linarith,by linarith,Q.jet.slice ht,
    fun z => (Q.jet.bd t ht z).trans (by linarith),fun z ne =>
      (Q.jet.supp t ht z ne).trans (by linarith),?_⟩
  intro z w
  exact (Q.jet.lip t ht z w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The restart length can be fixed before all the prefix lengths. In
particular it does not depend on a Lipschitz bound for the phase derivative. -/
theorem lift_interval (I : Datum) (Q : Tower.First T) (h0 : Q.f 0 = I.p) (tn : 0 ≤ T) :
    ∃ P : Density T, P.f 0 = I.p := by
  let R := 4*Q.c₀
  let L := 2*max 1 Q.cf
  let δ := radius R L
  have dp : 0 < δ := positive R L
  have step (n : ℕ) : ∀ s ∈ Icc 0 T, s ≤ n*δ → ∃ P : Density s, P.f 0 = I.p := by
    induction n with
    | zero =>
      intro s _ hs
      have u : s ≤ I.time := (show s ≤ 0 by simpa using hs).trans I.positive.le
      exact ⟨I.solution.shorten u,I.solution_initial⟩
    | succ n ih =>
      intro s hs h
      by_cases l : s ≤ n*δ
      · exact ih _ hs l
      let x := (n:ℝ)*δ
      have hx : x ∈ Icc 0 T := ⟨by unfold x; positivity,(le_of_not_ge l).trans hs.2⟩
      obtain ⟨P,e⟩ := ih x hx le_rfl
      have agrees : P.f x = Q.f x :=
        compare_first P (restrictFirst Q hx.2) (e.trans h0.symm) x ⟨hx.1,le_rfl⟩
      have seed : Seed (P.f x) R L := by rw [agrees]; exact restart_seed Q hx
      obtain ⟨g,a,b⟩ := solve seed (at_time P ⟨hx.1,le_rfl⟩) dp.le le_rfl
      obtain ⟨V,m⟩ := glue P hx.1 dp a b
      have bound : s ≤ x+δ := by rw [Nat.cast_succ,add_mul,one_mul] at h; exact h
      exact ⟨V.shorten bound,(m 0 ⟨le_rfl,hx.1⟩).trans e⟩
  obtain ⟨n,h⟩ := exists_nat_gt (T/δ)
  exact step n T ⟨tn,le_rfl⟩ ((div_lt_iff₀ dp).mp h).le

/-- The same function, including its initial value, satisfies the full
density interface used in the return integrals. Positivity, probability
normalization and the uniform Lipschitz estimate are consequences. -/
theorem realize (I : Datum) (Q : Tower.First T) (h0 : Q.f 0 = I.p) (tn : 0 ≤ T) :
    ∃ P : Density T, P.f = Q.f := by
  obtain ⟨P,e⟩ := lift_interval I Q h0 tn
  have a := compare_first P Q (e.trans h0.symm)
  exact ⟨{
    f := Q.f
    c₀ := P.c₀
    cf := P.cf
    hc₀ := P.hc₀
    hcf := P.hcf
    fc := Q.fc
    df := Q.df
    derivative := Q.derivative
    vlasov := Q.vlasov
    phaseD := P.phaseD
    phaseDeriv := fun t ht => by rw [← a t ht]; exact P.phaseDeriv t ht
    derivBound := P.derivBound
    nonneg := fun t ht => by rw [← a t ht]; exact P.nonneg t ht
    bounded := fun t ht => by rw [← a t ht]; exact P.bounded t ht
    support := fun t ht => by rw [← a t ht]; exact P.support t ht
    prob := by rw [h0]; exact I.prob
    phaseC := P.phaseC
    phaseLip := P.phaseLip
  },rfl⟩

end C11
end
end CoulombR12
