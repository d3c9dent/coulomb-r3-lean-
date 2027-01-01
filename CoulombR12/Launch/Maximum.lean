import CoulombR12.Launch.Regular

/-! The supremum over all targets is attained when the family is
nonempty. Its superlevel sets are closed under continuous variations of
the launching curve and of the prefix, hence it is Borel in the sample. -/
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


def test (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ)
    (X : Curve) (s : ℝ) :=
  sSup (insert (0:ℝ) (reg P K L d p s X '' good P D p n))

lemma bounded (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ)
    (X : Curve) (s : ℝ) :
    BddAbove (insert (0:ℝ) (reg P K L d p s X '' good P D p n)) := by
  refine ⟨(law P L).real univ,?_⟩
  rintro b (rfl|⟨Z,_,rfl⟩)
  · exact measureReal_nonneg
  exact measureReal_mono (subset_univ _)

lemma nn : 0 ≤ test P K L d D n p X s :=
  le_csSup (bounded ..) (mem_insert _ _)

theorem reg_le (z : Z ∈ good P D p n) : reg P K L d p s X Z ≤ test P K L d D n p X s :=
  le_csSup (bounded ..) (mem_insert_of_mem _ (mem_image_of_mem _ z))

theorem test_le (an : 0 ≤ A)
    (h : ∀ Z ∈ good P D p n, reg P K L d p s X Z ≤ A) :
    test P K L d D n p X s ≤ A := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro b (rfl|⟨Z,z,rfl⟩)
  · exact an
  exact h Z z

theorem attained (k : Range K L) (dn : 0 ≤ D)
    (u : (good P D p n).Nonempty) (d s : ℝ) (X : Curve) :
    ∃ Z ∈ good P D p n, test P K L d D n p X s = reg P K L d p s X Z := by
  have h := reg_usc (B:=Curve) P k d p (continuous_const (y:=X)) continuous_id
    (continuous_const (y:=s))
  obtain ⟨Z,v,g⟩ := UpperSemicontinuousOn.exists_isMaxOn u (good_compact P dn p n)
    (h.upperSemicontinuousOn _)
  exact ⟨Z,v,le_antisymm (test_le measureReal_nonneg fun _ e => g e) (reg_le v)⟩

theorem trigger (k : Range K L) (dn : 0 ≤ D) (ap : 0 < A) :
    A ≤ test P K L d D n p X s ↔
      ∃ Z ∈ good P D p n, A ≤ reg P K L d p s X Z := by
  refine ⟨fun e => ?_,fun ⟨Z,h,t⟩ => t.trans (reg_le h)⟩
  have u : (good P D p n).Nonempty := by
    by_contra f
    exact not_le_of_gt ap (e.trans (test_le le_rfl (fun _ g => (f ⟨_,g⟩).elim)))
  obtain ⟨Z,b,c⟩ := attained k dn u d s X
  exact ⟨Z,b,e.trans_eq c⟩

theorem upper {B : Type*} [TopologicalSpace B] {F : B → Curve} {S : B → ℝ}
    (P : Density T) (k : Range K L) (dn : 0 ≤ D) (d : ℝ) (n : ℕ) (p : ℝ)
    (x : Continuous F) (t : Continuous S) :
    UpperSemicontinuous fun e => test P K L d D n p (F e) (S e) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr ?_
  intro A
  rcases le_or_gt A 0 with a|a
  · have e : (fun e => test P K L d D n p (F e) (S e)) ⁻¹' Ici A = univ :=
      eq_univ_of_forall fun _ => a.trans nn
    rw [e]
    exact isClosed_univ
  have g := reg_usc (B:=B × Curve) P k d p (x.comp continuous_fst)
    continuous_snd (t.comp continuous_fst)
  have u := project (good_compact P dn p n) (upperSemicontinuous_iff_isClosed_preimage.mp g A)
  have eq : (fun e => test P K L d D n p (F e) (S e)) ⁻¹' Ici A =
      {e | ∃ Z ∈ good P D p n, A ≤ reg P K L d p (S e) (F e) Z} :=
    Set.ext fun _ => trigger k dn a
  rw [eq]
  exact u

theorem measurable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    {F : B → Curve} {S : B → ℝ} (P : Density T) (k : Range K L) (dn : 0 ≤ D)
    (d : ℝ) (n : ℕ) (p : ℝ) (x : Continuous F) (t : Continuous S) :
    Measurable fun e => test P K L d D n p (F e) (S e) :=
  (upper P k dn d n p x t).measurable

end LaunchTest
end
end CoulombR12
