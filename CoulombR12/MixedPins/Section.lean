import CoulombR12.Inflate.Ordered

/-! Iterated outer section bounds with conditioning on arbitrary remaining variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X : Type} [DecidableEq I] [MeasurableSpace X] {s S : Finset I}
    {ν : I → Measure X}
    {c : I → ℝ≥0∞} {w : I → (I → X) → ℝ≥0∞} {rank : I → ℕ} {p : I → X}
    {f : (I → X) → ℝ≥0∞} {E : Set (I → X)} {z : ℝ≥0∞} {j : I}

def equal (s : Finset I) (p q : I → X) := ∀ i ∉ s, q i = p i

def sectionSet (E : Set (I → X)) (s : Finset I) (j : I) (p : I → X) :=
  {x | ∃ q ∈ E, equal s p q ∧ q j = x}

/-- A different dominating function can be chosen for every fixed section.
Only the functions of the one variable being integrated have to be measurable. -/
def bound (E : Set (I → X)) (s : Finset I) (j : I) (p : I → X) (w : (I → X) → ℝ≥0∞)
    (ν : Measure X) (c : ℝ≥0∞) :=
  ∃ g : X → ℝ≥0∞, Measurable g ∧ (∫⁻ x, g x ∂ν) ≤ c ∧ ∀ q ∈ E, equal s p q → w q ≤ g (q j)

omit [DecidableEq I] in
lemma by_area (a : ν j (sectionSet E s j p) ≤ z) :
    bound E s j p (fun _ => 1) (ν j) z := by
  let A := toMeasurable (ν j) (sectionSet E s j p)
  have m : MeasurableSet A := measurableSet_toMeasurable _ _
  refine ⟨A.indicator (fun _ => 1),measurable_const.indicator m,?_,?_⟩
  · rw [lintegral_indicator_const m,one_mul,measure_toMeasurable]
    exact a
  intro q e h
  exact le_of_eq (indicator_of_mem (show q j ∈ A from
    subset_toMeasurable _ _ ⟨q,e,h,rfl⟩) (fun _ => (1:ℝ≥0∞))).symm

def Bounds (E : Set (I → X)) (S : Finset I) (rank : I → ℕ)
    (w : I → (I → X) → ℝ≥0∞) (ν : I → Measure X) (c : I → ℝ≥0∞) :=
  ∀ s ⊆ S, ∀ j ∈ s, (∀ i ∈ s, rank j ≤ rank i) → ∀ p, bound E s j p (w j) (ν j) (c j)

variable [∀ i, SigmaFinite (ν i)]

theorem fold (h : Bounds E S rank w ν c) (m : Measurable f) (t : s ⊆ S)
    (active : ∀ q, equal s p q → f q ≠ 0 → q ∈ E ∧ f q ≤ z * ∏ i ∈ s, w i q) :
    lmarginal ν s f p ≤ z * ∏ i ∈ s, c i := by
  induction s using Finset.strongInductionOn generalizing p z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with a|a
    · subst s
      simp only [lmarginal_empty,Finset.prod_empty,mul_one]
      by_cases i : f p = 0
      · rw [i]; exact bot_le
      simpa using (active p (fun _ _ => rfl) i).2
    obtain ⟨j,hj,low⟩ := Finset.exists_min_image s rank a
    obtain ⟨g,mg,b,fee⟩ := h s t j hj low p
    have val (x : X) : lmarginal ν (s.erase j) f (update p j x) ≤
        z * g x * ∏ i ∈ s.erase j, c i := by
      apply ih _ (Finset.erase_ssubset hj) ((Finset.erase_subset j s).trans t)
      intro q eq nz
      have e : equal s p q := by
        intro i ki
        exact (eq i (fun l => ki (Finset.mem_erase.mp l).2)).trans
          (update_of_ne (by rintro rfl; contradiction) _ _)
      obtain ⟨u,v⟩ := active q e nz
      have d := fee q u e
      have k : q j = x := (eq j (Finset.notMem_erase _ _)).trans (update_self ..)
      rw [k] at d
      rw [← Finset.mul_prod_erase s _ hj,←mul_assoc] at v
      exact ⟨u,v.trans (mul_le_mul_left (mul_le_mul_right d _) _)⟩
    rw [lmarginal_erase f m hj,← Finset.mul_prod_erase s c hj,←mul_assoc]
    refine (lintegral_mono val).trans ?_
    rw [lintegral_mul_const (f:=fun x => z*g x) _ (measurable_const.mul mg),lintegral_const_mul _ mg]
    exact mul_le_mul_left (mul_le_mul_right b _) _

end
end CoulombR12.MixedPins
