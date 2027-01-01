import CoulombR12.Exceptional.Square

/-! Packing by a common measured resource. The centres and the choices
of their measurable velocity sets need not depend measurably on each other. -/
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


theorem greedy {X : Type*} [MetricSpace X] {U : Set X} (rp : 0 < r)
    (bound : ∀ F : Finset X, (↑F : Set X) ⊆ U →
      (↑F : Set X).Pairwise (fun x y => r ≤ dist x y) → (F.card:ℝ) ≤ C) :
    ∃ F : Finset X, (F.card:ℝ) ≤ C ∧ U ⊆ ⋃ x ∈ F, ball x r := by
  by_contra! h
  have g : ∀ n : ℕ, ∃ F : Finset X, F.card = n ∧ (↑F : Set X) ⊆ U ∧
      (↑F : Set X).Pairwise (fun x y => r ≤ dist x y) := by
    intro n
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨F,f,s,p⟩ := ih
      obtain ⟨x,hx,a⟩ := not_subset.mp (h F (bound F s p))
      have b (y : X) (hy : y ∈ F) : r ≤ dist x y :=
        le_of_not_gt fun q => a (mem_iUnion₂.mpr ⟨y,hy,q⟩)
      have c : x ∉ F := by
        intro f
        have z := b _ f
        rw [dist_self] at z
        exact rp.not_ge z
      refine ⟨insert x F,by rw [Finset.card_insert_of_notMem c,f],?_⟩
      rw [Finset.coe_insert]
      refine ⟨insert_subset hx s,?_⟩
      rintro u (rfl|hu) v (rfl|hv) ne
      · exact False.elim (ne rfl)
      · exact b _ hv
      · rw [dist_comm]; exact b _ hu
      · exact p hu hv ne
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨F,f,i,j⟩ := g n
  exact hn.not_ge (f ▸ bound F i j)

section
variable {X ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [Fintype ι] (S : ι → Set X)

lemma moment_pair (m : ∀ i, MeasurableSet (S i)) (l : ν.real univ ≤ L) (lp : 0 < L) :
    (∑ i, ν.real (S i))^2 ≤ L * ∑ i, ∑ j, ν.real (S i ∩ S j) := by
  let f (i : ι) := (S i).indicator (1 : X → ℝ)
  let g (i j : ι) := (S i ∩ S j).indicator (1 : X → ℝ)
  have fi (i : ι) (_ : i ∈ Finset.univ) : Integrable (f i) ν :=
    (integrable_const _).indicator (m i)
  have gi (i j : ι) (_ : j ∈ Finset.univ) : Integrable (g i j) ν :=
    (integrable_const _).indicator ((m i).inter (m j))
  have h (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun x => ∑ j, g i j x) ν :=
    integrable_finsetSum _ (gi i)
  have e (x : X) : (∑ i, f i x)^2 ≤ ∑ i, ∑ j, g i j x := by
    rw [sq,Finset.sum_mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases a : x ∈ S i <;> by_cases b : x ∈ S j <;> simp [f,g,a,b]
  have a := square_sum (integrable_finsetSum _ fi) (integrable_finsetSum _ h)
    (Eventually.of_forall e) l lp
  rw [integral_finsetSum _ fi,integral_finsetSum _ h] at a
  simp_rw [show ∀ i, (∫ x, ∑ j, g i j x ∂ν) = ∑ j, ∫ x, g i j x ∂ν from
    fun i => integral_finsetSum _ (gi i)] at a
  simpa only [f,g,integral_indicator_one (m _),integral_indicator_one ((m _).inter (m _))] using a

theorem pack_bound (m : ∀ i, MeasurableSet (S i)) (l : ν.real univ ≤ L) (lp : 0 < L)
    (rp : 0 < r) (mass : ∀ i, r ≤ ν.real (S i))
    (qn : 0 ≤ q) (common : ∀ i j, i ≠ j → ν.real (S i ∩ S j) ≤ q)
    (small : 2*L*q ≤ r^2) :
    (Fintype.card ι : ℝ) * r^2 ≤ 2*L^2 := by
  let M : ℝ := Fintype.card ι
  have p : 0 ≤ M := by unfold M; positivity
  have a : M*r ≤ ∑ i, ν.real (S i) := by
    simpa [M] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mass i)
  have b (i : ι) : (∑ j, ν.real (S i ∩ S j)) ≤ L + M*q := by
    have e : ∀ j, ν.real (S i ∩ S j) ≤ (if i = j then L else 0) + q := by
      intro j
      split_ifs with h
      · exact (measureReal_mono (subset_univ _)).trans (l.trans (le_add_of_nonneg_right qn))
      · simpa using common i j h
    simpa [Finset.sum_add_distrib,M] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)
  have y : (∑ i, ∑ j, ν.real (S i ∩ S j)) ≤ M*(L+M*q) := by
    simpa [M,mul_add] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)
  have z := (pow_le_pow_left₀ (mul_nonneg p rp.le) a 2).trans
    ((moment_pair S m l lp).trans (mul_le_mul_of_nonneg_left y lp.le))
  change M*r^2 ≤ _
  rcases p.eq_or_lt with h|h
  · rw [←h,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ h
  nlinarith only [z,mul_le_mul_of_nonneg_left small (sq_nonneg M)]
end

end Exceptional
end
end CoulombR12
