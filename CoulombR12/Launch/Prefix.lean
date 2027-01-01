import CoulombR12.Launch.Maximum

/-! Lipschitz continuity of the maximum in the prefix date, without
any continuity assumption on a maximizing target as a function of time. -/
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


lemma reg_mono (st : s ≤ t) (pq : p ≤ q) (k : K ⊆ K') :
    reg P K L d p s X Z ≤ reg P K' L d q t X Z := by
  apply measureReal_mono
  · rintro e ⟨h,r,b,f,g,j,v,w⟩
    exact ⟨h,r.trans st,b,f,g,k j,v,w.trans pq⟩
  · exact measure_ne_top _ _

lemma mono (dn : 0 ≤ D) (st : s ≤ t) (pn : 0 ≤ p) (pq : p ≤ q) (k : K ⊆ K') :
    test P K L d D n p X s ≤ test P K' L d D n q X t :=
  test_le nn fun _ z => (reg_mono st pq k).trans (reg_le (good_mono P dn pn pq n z))

lemma monotone (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ) (X : Curve) :
    Monotone (test P K L d D n p X) :=
  fun _ _ st => test_le nn fun _ z => (reg_mono st le_rfl Subset.rfl).trans (reg_le z)

def constant (P : Density T) (L : ℝ) := (velocities (domainSize P L)).real univ
lemma cn (P : Density T) (L : ℝ) : 0 ≤ constant P L := measureReal_nonneg

lemma slab_cost (P : Density T) (L : ℝ) (st : s ≤ t) :
    (law P L).real (Icc s t ×ˢ univ) ≤ constant P L*(t-s) := by
  rw [law,launches,measureReal_prod_prod,constant,mul_comm]
  exact mul_le_mul_of_nonneg_left (time_Icc T s t st) measureReal_nonneg

lemma initial (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ) (X : Curve) :
    test P K L d D n p X 0 = 0 := by
  refine le_antisymm (test_le le_rfl ?_) nn
  intro Z _
  have u : event P K d p 0 X Z ⊆ Icc (0:ℝ) 0 ×ˢ univ :=
    fun _ h => ⟨⟨h.1.1,h.2.1⟩,trivial⟩
  exact (measureReal_mono u).trans ((slab_cost P L le_rfl).trans_eq (by ring))

lemma reg_step (P : Density T) (K : Set PhasePoint) (L d p : ℝ) (X Z : Curve) (st : s ≤ t) :
    reg P K L d p t X Z ≤ reg P K L d p s X Z + constant P L*(t-s) := by
  have u : event P K d p t X Z ⊆ event P K d p s X Z ∪ Icc s t ×ˢ univ := by
    rintro e ⟨h,i,j⟩
    rcases le_total e.1 s with a|a
    · exact Or.inl ⟨h,a,j⟩
    exact Or.inr ⟨⟨a,i⟩,trivial⟩
  exact (measureReal_mono u).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl (slab_cost P L st)))

lemma step (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ)
    (p : ℝ) (X : Curve) (st : s ≤ t) :
    test P K L d D n p X t ≤ test P K L d D n p X s + constant P L*(t-s) :=
  test_le (add_nonneg nn (mul_nonneg (cn P L) (sub_nonneg.mpr st))) fun Z z =>
    (reg_step P K L d p X Z st).trans (add_le_add (reg_le z) le_rfl)

theorem lipschitz (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ)
    (p : ℝ) (X : Curve) :
    LipschitzWith ⟨constant P L,cn P L⟩ (test P K L d D n p X) := by
  apply LipschitzWith.of_dist_le_mul
  suffices w : ∀ s t : ℝ, s ≤ t → dist (test P K L d D n p X t) (test P K L d D n p X s) ≤
      constant P L*dist t s by
    intro s t
    rcases le_total s t with h|h
    · rw [dist_comm,dist_comm s]
      exact w s t h
    exact w t s h
  intro s t h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (monotone P K L d D n p X h))]
  linarith only [step P K L d D n p X h]

theorem continuous (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ) (X : Curve) :
    Continuous (test P K L d D n p X) := (lipschitz P K L d D n p X).continuous

end LaunchTest
end
end CoulombR12
