import CoulombR12.Directional.Uniform

/-! The directional lower envelope, including its stability under perturbations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

def form (A : R3 →L[ℝ] R3) (w : R3) := ⟪w,A w⟫

/-- The infimum runs over the whole physical space at each fixed time. -/
def m (P : Density T) (t : ℝ) (w : R3) := ⨅ x : R3, form (P.J t x) w

theorem bilinear {A : R3 →L[ℝ] R3} (h : ‖A‖ ≤ M) (x y : R3) :
    |⟪x,A y⟫| ≤ M*‖x‖*‖y‖ := by
  exact (abs_real_inner_le_norm x (A y)).trans
    ((mul_le_mul_of_nonneg_left (A.le_of_opNorm_le h y) (norm_nonneg x)).trans_eq (by ring))

theorem form_bound {A : R3 →L[ℝ] R3} (h : ‖A‖ ≤ M) (w : R3) :
    |form A w| ≤ M*‖w‖^2 := (bilinear h _ _).trans_eq (by ring)

lemma lower (P : Density T) (ht : t ∈ Icc 0 T) (w : R3) :
    -(P.M*‖w‖^2) ≤ m P t w :=
  le_ciInf fun x => (abs_le.mp (form_bound (P.bj t ht x) w)).1

lemma at_pos (P : Density T) (ht : t ∈ Icc 0 T) (w x : R3) :
    m P t w ≤ form (P.J t x) w := by
  apply ciInf_le _ x
  refine ⟨-(P.M*‖w‖^2),?_⟩
  rintro _ ⟨y,rfl⟩
  exact (abs_le.mp (form_bound (P.bj t ht y) w)).1

lemma upper (P : Density T) (ht : t ∈ Icc 0 T) (w : R3) :
    m P t w ≤ P.M*‖w‖^2 :=
  (at_pos P ht w 0).trans (abs_le.mp (form_bound (P.bj t ht _) w)).2

lemma bound (P : Density T) (ht : t ∈ Icc 0 T) (w : R3) :
    |m P t w| ≤ P.M*‖w‖^2 := abs_le.mpr ⟨lower P ht w,upper P ht w⟩

@[simp] theorem m_zero (P : Density T) (t : ℝ) : m P t 0 = 0 := by
  simp [m,form]

lemma compare {U : ℝ} (P : Density T) (Q : Density U) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 U) (v w : R3)
    (a : ∀ x, |form (P.J t x) v - form (Q.J s x) w| ≤ ε) :
    |m P t v - m Q s w| ≤ ε := by
  have h : m P t v ≤ m Q s w + ε := by
    apply le_ciInf_add
    intro x
    exact (at_pos P ht v x).trans (by linarith [(abs_le.mp (a x)).2])
  have k : m Q s w ≤ m P t v + ε := by
    apply le_ciInf_add
    intro x
    exact (at_pos Q hs w x).trans (by linarith [(abs_le.mp (a x)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem perturb {U : ℝ} (P : Density T) (Q : Density U) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 U) (v : R3) (a : ∀ x, ‖P.J t x-Q.J s x‖ ≤ ε) :
    |m P t v - m Q s v| ≤ ε * ‖v‖^2 := by
  apply compare P Q ht hs
  intro x
  change |⟪v,P.J t x v⟫ - ⟪v,Q.J s x v⟫| ≤ _
  rw [← inner_sub_right]
  exact form_bound (a x) v

lemma vector (P : Density T) (ht : t ∈ Icc 0 T) (v w : R3) :
    |m P t v - m P t w| ≤ P.M*(‖v‖+‖w‖)*‖v-w‖ := by
  apply compare P P ht ht
  intro x
  have e : form (P.J t x) v - form (P.J t x) w =
      ⟪v,P.J t x (v-w)⟫ + ⟪v-w,P.J t x w⟫ := by
    rw [form,form,map_sub,inner_sub_left,inner_sub_right];ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add (bilinear (P.bj _ ht x) _ _)
    (bilinear (P.bj _ ht x) _ _)).trans_eq (by ring))

end
end CoulombR12.Directional
