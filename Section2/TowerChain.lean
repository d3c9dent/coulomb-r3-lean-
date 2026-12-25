import CoulombR3.Section2.TowerLimit
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

def B (n : ℕ) (D C : ℝ) (f : X → Y) := (∀ x, ‖f x‖ ≤ C) ∧ J n D (C*D) f
variable {f : X → Y} {g : X → Z}
def F (n : ℕ) : ℝ := 2^(n+1)
theorem oneF (n : ℕ) : 1 ≤ F n := one_le_pow₀ (by norm_num)

theorem B.bilin (h : B n D C f) (k : B n D M g) (hd : 0 ≤ D)
    (A : Y →L[ℝ] Z →L[ℝ] W) (ha : ∀ a b, ‖A a b‖ ≤ ‖a‖*‖b‖) :
    B n D (F n*C*M) (fun x => A (f x) (g x)) := by
  induction n generalizing Y Z W C M with
  | zero =>
    have hc := (norm_nonneg _).trans (h.1 0)
    have hm := (norm_nonneg _).trans (k.1 0)
    constructor
    · intro x
      exact (ha _ _).trans (mul_le_mul ((h.1 x).trans (le_mul_of_one_le_left hc (oneF _)))
        (k.1 x) (norm_nonneg _) (by unfold F; positivity))
    apply base.mpr
    intro x y
    rw [show A (f x) (g x) - A (f y) (g y) =
      A (f x) (g x-g y) + A (f x-f y) (g y) by simp [map_sub] ]
    refine (norm_add_le ..).trans ((add_le_add ((ha _ _).trans
      (mul_le_mul (h.1 x) (k.2.lip x y) (norm_nonneg _) hc)) ((ha _ _).trans
      (mul_le_mul (h.2.lip x y) (k.1 y) (norm_nonneg _) (by positivity)))).trans ?_)
    unfold F
    exact le_of_eq (by ring)
  | succ n ih =>
    have hc := (norm_nonneg _).trans (h.1 0)
    have hm := (norm_nonneg _).trans (k.1 0)
    obtain ⟨a,b,c⟩ := succ.mp h.2
    obtain ⟨d,e,l⟩ := succ.mp k.2
    have r := ih (C := C) (M := M*D) (f := f) (g := fderiv ℝ g)
      ⟨h.1,h.2.lower⟩ ⟨e,l⟩ (A.precompR X) (fun u v =>
        opNorm_le_bound _ (by positivity) fun x => (ha u (v x)).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (v.le_opNorm _) (norm_nonneg _)))
    have s := ih (C := C*D) (M := M) (f := fderiv ℝ f) (g := g)
      ⟨b,c⟩ ⟨k.1,k.2.lower⟩ (A.precompL X) (fun u v =>
        opNorm_le_bound _ (by positivity) fun x => (ha (u x) v).trans (by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (u.le_opNorm _) (norm_nonneg _)))
    constructor
    · intro x
      exact (ha _ _).trans (mul_le_mul ((h.1 x).trans (le_mul_of_one_le_left hc (oneF _)))
        (k.1 x) (norm_nonneg _) (by unfold F; positivity))
    rw [show F (n+1)*C*M*D = F n*C*(M*D)+F n*(C*D)*M by unfold F; ring]
    apply mk (fun x => A.hasFDerivAt_of_bilinear (a x).hasFDerivAt (d x).hasFDerivAt)
    · exact fun x => (norm_add_le ..).trans (add_le_add (r.1 x) (s.1 x))
    rw [add_mul]
    exact r.2.add s.2

def cost : ℕ → ℝ → ℝ
  | 0, c => c
  | n+1, c => F n * max 1 (cost n c) * c

theorem J.compose {u : Y → Z} (h : J n D C f) (k : J n D M u)
    (hd : 0 ≤ D) (hm : 0 ≤ M) :
    J n D (cost n C * M) (u ∘ f) := by
  induction n generalizing Z M with
  | zero =>
    apply base.mpr
    intro x y
    rw [cost,mul_comm C, mul_assoc]
    exact (k.lip _ _).trans (mul_le_mul_of_nonneg_left (h.lip x y) hm)
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    obtain ⟨d,e,l⟩ := succ.mp k
    have r : B n D (max 1 (cost n C)*M) ((fderiv ℝ u) ∘ f) := by
      constructor
      · exact fun x => (e _).trans (le_mul_of_one_le_left hm (le_max_left ..))
      rw [mul_assoc]
      exact (ih h.lower l (mul_nonneg hm hd)).mono
        (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hm hd)) hd
    have s := r.bilin (show B n D C (fderiv ℝ f) from ⟨b,c⟩) hd
      (compL ℝ X Y Z) (fun x y => opNorm_comp_le _ _)
    rw [cost,show F n * max 1 (cost n C) * C * M =
      F n * (max 1 (cost n C)*M) * C by ring]
    exact mk (fun x => (d (f x)).hasFDerivAt.comp x (a x).hasFDerivAt) s.1 s.2
end
end CoulombR3.Section2.Background.Picard.Tower


